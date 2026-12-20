"""Exact replay of independent cases through prepared native compositions."""

from __future__ import annotations

from array import array
from collections.abc import Iterator, Mapping
from dataclasses import dataclass, field
from functools import cached_property
from math import floor
from types import MappingProxyType, ModuleType
from typing import TYPE_CHECKING, Any, NamedTuple, NotRequired, TypedDict

from nca import native
from nca.abi import Manifest, Message, Module, TypeId
from nca.episodes import GraphSession, Packed, PortExpert, PreparedGraph, Workspace, _raise_graph_limit
from nca.memory import IndexedRecords, MemoryBackend, MemoryRecord
from nca.objects import Ref
from nca.planner.terms import Apply, Plan, output_type, plan_postorder
from nca.retention import ReplayResult, _Baseline
from nca.retention.native import PayloadSlices, _BASELINE_BYTES, _ordered_records

if TYPE_CHECKING:
    from nca.retention.routes import ProtectedRoute


class GraphReplayVerdict(NamedTuple):
    """Whether the candidate passes both loss limits, and the two comparisons."""

    accepted: bool
    retained_losses: int
    retained_wins: int
    current_losses: int
    current_wins: int


class _IndexedReplayResult(TypedDict):
    verdict: dict[str, Any]
    outcomes: bytes
    program: NotRequired[bytes]


class _AdmittedGraph(NamedTuple):
    tape: PreparedGraph
    manifests: tuple[Manifest, ...]


@dataclass(frozen=True)
class _IndexedEvidence:
    references: tuple[Ref, ...]
    bits: bytes

    @cached_property
    def outcomes(self) -> tuple[bool, ...]:
        return tuple(map(bool, self.bits))

    @classmethod
    def from_baseline(cls, baseline: _Baseline) -> _IndexedEvidence:
        references, bits = (tuple(baseline), "".join(baseline.values())) if isinstance(baseline, dict) else baseline
        return cls(references, bits.encode("ascii").translate(_BASELINE_BYTES))


def _program(graph: PreparedGraph) -> dict[str, object]:
    if graph._map_scratch is not None:
        raise ValueError("graph replay needs a prepared graph without map stages")
    return dict(program=graph._program, paths=graph._paths, columns=graph._columns, confidence=graph._confidence)


def _graph_programs(current: PreparedGraph, candidate: PreparedGraph) -> tuple[dict[str, object], dict[str, object]]:
    if current.contract is None or current.contract != candidate.contract:
        raise ValueError("graph replay requires matching typed graph contracts")
    return _program(current), _program(candidate)


class PreparedGraphReplay:
    """Replay two versions of the same graph contract through a fixed-size case batch.

    Each case starts with no previous answer and gets the declared budget of
    each graph. An abstention is wrong. Correctness is exact byte equality
    with the supplied nonempty label. The caller supplies trusted baseline
    bits in case order. Experts must give repeatable answers without side effects.
    Use separate instances for concurrent calls.
    """

    def __init__(self, current: PreparedGraph, candidate: PreparedGraph, *, steps: int | None = None,
                 scratch_bytes: int | None = None) -> None:
        self._current, self._candidate = _graph_programs(current, candidate)
        if steps is None:
            if current.steps != candidate.steps:
                raise ValueError("graph replay requires the same case count for both graphs")
            steps = current.steps
        if type(steps) is not int or steps < 0:
            raise ValueError("graph replay steps must be a nonnegative integer")
        replay = getattr(native.load("episodes"), "replay_graphs", None)
        if replay is None:
            raise RuntimeError("graph replay requires a native episodes extension with replay_graphs")
        self._replay = replay
        count = steps
        if scratch_bytes is None:
            scratch_bytes = max(len(current._scratch), len(candidate._scratch))
        if type(scratch_bytes) is not int or not 0 <= scratch_bytes < 1 << 63:
            raise ValueError("graph replay scratch_bytes must be a nonnegative signed integer")
        self._work = dict(scratch=bytearray(scratch_bytes),
                          answers=bytearray(count * max(current.capacity, candidate.capacity)),
                          lengths=array("q", [0]) * count, choices=array("q", [0]) * count,
                          staged=bytearray(2 * count))
        self._outcomes = bytearray(2 * count)
        bits = memoryview(self._outcomes).toreadonly()
        self._views = bits[:count], bits[count:]
        self._ready = False

    def gate(self, observations: Packed, labels: Packed, baseline: bytes | bytearray | memoryview, *,
             max_losses: int = 0) -> GraphReplayVerdict:
        """Apply the same case-loss limit against the retained and current outcomes."""
        if type(max_losses) is not int or not 0 <= max_losses < 1 << 63:
            raise ValueError("max_losses must be a nonnegative signed integer")
        cases = dict(inputs=observations.data, input_ends=observations.ends,
                     labels=labels.data, label_ends=labels.ends, baseline=baseline)
        verdict = self._replay(self._current, self._candidate, cases, self._work, max_losses, self._outcomes)
        self._ready = True
        return GraphReplayVerdict(**verdict)

    def outcomes(self) -> tuple[memoryview, memoryview]:
        """Borrow the current and candidate verdict bits of the last successful replay."""
        if not self._ready:
            raise RuntimeError("run graph replay before inspecting outcomes")
        return self._views


def exact_bytes(answer: object, label: object) -> bool:
    """Score the nonempty byte answers accepted by native graph replay."""
    return type(answer) is bytes and bool(answer) and type(label) is bytes and answer == label


@dataclass(frozen=True, slots=True)
class ReplayPayload:
    """Decode a unary graph's input and label from fixed windows in a retained payload."""

    input_type: TypeId
    slices: PayloadSlices

    def __call__(self, record: MemoryRecord) -> tuple[tuple[Message, ...], bytes]:
        value, label = self.slices(record)
        return (Message(self.input_type, value, record.producer),), label


class _GraphRegistration(NamedTuple):
    kernel: ModuleType
    inputs: tuple[TypeId, ...]
    types: tuple[TypeId, ...]
    experts: tuple[tuple[int, Manifest, int], ...]
    session: GraphSession


@dataclass(frozen=True, slots=True)
class GraphReplayBinding:
    """Trusted native implementations and workspace limits for a protected graph.

    Implementations are keyed by exact module identity, as in the package
    port registry. Each implementation must reproduce its module on byte
    inputs. The graph executes effect-free applications without requests.
    Treat registered libraries as immutable for the lifetime of the binding.
    """

    implementations: Mapping[str, PortExpert]
    capacity: int
    scratch_bytes: int
    intermediate_capacity: int | None = None
    batch_cases: int = 1024
    tape_cells: int = 1 << 20
    _registration: _GraphRegistration | None = field(default=None, init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        ports = dict(self.implementations)
        if any(not isinstance(key, str) or not key or not isinstance(port, PortExpert) for key, port in ports.items()):
            raise ValueError("native implementations map version identities to port experts")
        sizes = (self.capacity, self.batch_cases, self.tape_cells)
        if self.intermediate_capacity is not None:
            sizes = (*sizes, self.intermediate_capacity)
        if any(type(size) is not int or not 0 < size < 1 << 63 for size in sizes):
            raise ValueError("graph replay sizes must be positive signed integers")
        if type(self.scratch_bytes) is not int or not 0 <= self.scratch_bytes < 1 << 63:
            raise ValueError("graph replay scratch_bytes must be a nonnegative signed integer")
        object.__setattr__(self, "implementations", MappingProxyType(ports))

    def compile(self, plan: Plan, modules: tuple[Module, ...], available: tuple[TypeId, ...], *,
                budget: int, cost_budget: float | None) -> PreparedGraph:
        return self._compile_nodes(tuple(plan_postorder(plan)), modules, available, budget=budget,
                                   cost_budget=cost_budget)

    def _compile_nodes(self, nodes: tuple[Plan, ...], modules: tuple[Module, ...], available: tuple[TypeId, ...], *,
                       budget: int, cost_budget: float | None) -> PreparedGraph:
        registration = self._registration_for(nodes, modules, available, cost_budget)
        graph = registration.session._prepare_plan_nodes(
            nodes, steps=0, capacity=self.capacity, budget=budget, confidence=0.0, scratch=bytearray(),
            cost_budget=None if cost_budget is None else floor(cost_budget),
            intermediate_capacity=self.intermediate_capacity, tape_cells=self.tape_cells)
        object.__setattr__(self, "_registration", registration)
        return graph

    def _registration_for(self, nodes: tuple[Plan, ...], modules: tuple[Module, ...], available: tuple[TypeId, ...],
                          cost_budget: float | None) -> _GraphRegistration:
        entries = []
        experts = []
        kinds = [output_type(nodes[-1])]
        for module in modules:
            manifest = module.manifest
            if (manifest.effects != frozenset() or getattr(module, "accounts_inside", False)
                    or any(getattr(module, hook, None) is not None for hook in ("demand", "decides", "relevant", "risk"))):
                raise ValueError("native replay requires effect-free experts with eager inputs and no host risk hooks")
            identity = getattr(module, "identity", None) or manifest.ref
            implementation = self.implementations.get(identity)
            if implementation is None:
                raise ValueError(f"no registered graph replay port for {identity}")
            if cost_budget is not None and implementation.cost != manifest.cost:
                raise ValueError("native replay prices must match the expert's declared cost")
            entries.append((module, implementation))
            experts.append((id(module), manifest, id(implementation)))
        # Concrete binding terms can introduce type constructors absent from
        # the generic signatures.
        for node in nodes:
            if isinstance(node, Apply):
                kinds.extend(kind for _, kind in node.binding)
        kernel = native.load("episodes")
        if kernel is None:
            raise RuntimeError("Graph replay requires a native episodes extension")
        types, registered = tuple(dict.fromkeys(kinds)), tuple(experts)
        previous = self._registration
        if (previous is not None and previous.kernel is kernel and previous.inputs == available
                and previous.types == types and previous.experts == registered):
            return previous
        session = GraphSession(entries, available, types, allow=frozenset())
        return _GraphRegistration(kernel, available, types, registered, session)


def _graph_cases(memory: MemoryBackend, route: ProtectedRoute, references: tuple[Ref, ...],
                 size: int) -> Iterator[tuple[Packed, Packed]]:
    codec = route.decode
    for start in range(0, len(references), size):
        requested = references[start:start + size]
        inputs, labels = bytearray(), bytearray()
        ends, label_ends = array("q"), array("q")
        for record in _ordered_records(memory, requested):
            values, label = codec(record)
            messages = tuple(values)
            if tuple(message.type_id for message in messages) != route.available:
                raise ValueError("decoded memory inputs do not match the protected route")
            if type(label) is not bytes or not label:
                raise ValueError("graph replay labels must be nonempty bytes")
            for message in messages:
                if type(message.payload) is not bytes or not message.payload:
                    raise ValueError("graph replay inputs must be nonempty bytes")
                inputs.extend(message.payload)
                ends.append(len(inputs))
            labels.extend(label)
            label_ends.append(len(labels))
        yield Packed(inputs, ends), Packed(labels, label_ends)


def _call_indexed_graph(memory: IndexedRecords, codec: ReplayPayload, references: tuple[Ref, ...], bits: bytes,
                        current: dict[str, object], candidate: dict[str, object], max_losses: int,
                        binding: GraphReplayBinding, *, budget: int | None = None,
                        cost_budget: int | None = None) -> _IndexedReplayResult:
    kernel = memory.store._kernel
    entry = "replay_indexed_graphs" if budget is None else "admit_indexed_graph"
    replay = getattr(kernel, entry, None)
    if replay is None:
        raise RuntimeError("indexed graph replay requires a rebuilt indexed_pages extension")
    source = memory._projection_source(codec.slices.input, codec.slices.label, binding.batch_cases)
    try:
        result = replay(current, candidate, source, references, bits,
                        binding.scratch_bytes, min(max_losses, len(references)))
    except kernel.IndexedGraphBindingError as error:
        memory._check_reader()
        if error.variant == "MissingRecord":
            raise KeyError(references[error.payload["index"]]) from error
        if error.variant == "EmptyPayload":
            raise ValueError("graph replay inputs and labels must be nonempty") from error
        if error.variant == "Storage":
            code = error.payload["code"]
            variants = kernel.RootError.variants
            if 1 <= code <= len(variants):
                memory.store._raise(variants[code - 1])
            raise
        if error.variant in {"Execution", "Preparation"}:
            episode_kernel = native.load("episodes")
            assert episode_kernel is not None
            code = error.payload["code"]
            error_class = episode_kernel.EpisodeError
            variant = error_class.variants[code - 1]
            function = "replay_graphs"
            if error.variant == "Preparation":
                assert budget is not None
                _raise_graph_limit(variant, budget, cost_budget)
                if variant == "InvalidContract":
                    raise ValueError("protected route is not well typed") from error
                function = "prepare_explicit_typed_graph" if candidate["target"] else "prepare_explicit_graph"
            failure = error_class(f"Elisa function '{function}' failed with EpisodeError.{variant} (error code {code})")
            vars(failure).update(code=code, variant=variant, function=function, payload=None,
                                 parameter=None, expected=None, path=None)
            raise failure from error
        if error.variant == "InvalidRequest":
            raise ValueError("invalid indexed graph replay request") from error
        raise
    memory._check_reader()
    return result


def _score_graph_pages(pages: Iterator[tuple[Packed, Packed]], bits: memoryview,
                       current: PreparedGraph, candidate: PreparedGraph, max_losses: int,
                       scratch_bytes: int) -> tuple[GraphReplayVerdict, bytearray]:
    retained_losses = retained_wins = current_losses = current_wins = 0
    outcomes = bytearray()
    replay: PreparedGraphReplay | None = None
    previous_count = 0
    for inputs, labels in pages:
        count = len(labels.ends)
        if replay is None or previous_count != count:
            replay = PreparedGraphReplay(current, candidate, steps=count, scratch_bytes=scratch_bytes)
            previous_count = count
        start = len(outcomes)
        verdict = replay.gate(inputs, labels, bits[start:start + count], max_losses=min(max_losses, count))
        retained_losses += verdict.retained_losses
        retained_wins += verdict.retained_wins
        current_losses += verdict.current_losses
        current_wins += verdict.current_wins
        outcomes.extend(replay.outcomes()[1])
    return GraphReplayVerdict(retained_losses <= max_losses and current_losses <= max_losses,
                              retained_losses, retained_wins, current_losses, current_wins), outcomes


def score_graph_route(memory: MemoryBackend, route: ProtectedRoute, baseline: _Baseline,
                      current: PreparedGraph, candidate: PreparedGraph,
                      max_losses: int, binding: GraphReplayBinding) -> tuple[ReplayResult, ReplayResult]:
    """Use one immutable attested ordering for both versions, and one limit across all pages."""
    references, outcomes_text = (tuple(baseline), "".join(baseline.values())) if isinstance(baseline, dict) else baseline
    bits = outcomes_text.encode("ascii").translate(_BASELINE_BYTES)
    if references and type(route.decode) is ReplayPayload and isinstance(memory, IndexedRecords):
        result = _call_indexed_graph(memory, route.decode, references, bits, *_graph_programs(current, candidate),
                                     max_losses, binding)
        verdict, outcomes = GraphReplayVerdict(**result["verdict"]), result["outcomes"]
    else:
        verdict, outcomes = _score_graph_pages(_graph_cases(memory, route, references, binding.batch_cases),
                                               memoryview(bits), current, candidate, max_losses, binding.scratch_bytes)
    return _graph_results(route.anchor, references, verdict, outcomes, max_losses)


def admit_indexed_candidate(memory: IndexedRecords, route: ProtectedRoute, evidence: _IndexedEvidence,
                            current: PreparedGraph, nodes: tuple[Plan, ...], modules: tuple[Module, ...],
                            binding: GraphReplayBinding, budget: int, cost_budget: float | None,
                            max_losses: int) -> tuple[ReplayResult, ReplayResult, _AdmittedGraph | None]:
    """Return the checked tape and the manifests used to prepare it on acceptance."""
    assert type(route.decode) is ReplayPayload
    registration = binding._registration_for(nodes, modules, route.available, cost_budget)
    session = registration.session
    price = None if cost_budget is None else floor(cost_budget)
    proposal = session._explicit_plan(nodes, capacity=binding.capacity, budget=budget, confidence=0.0,
                                      cost_budget=price, intermediate_capacity=binding.intermediate_capacity,
                                      tape_cells=binding.tape_cells)
    contract = current.contract
    if contract is None or contract.inputs != route.available or contract.output != proposal.goal:
        raise ValueError("graph replay requires matching typed graph contracts")
    row = _call_indexed_graph(memory, route.decode, evidence.references, evidence.bits, _program(current),
                              session._indexed_proposal(proposal), max_losses, binding, budget=budget,
                              cost_budget=price)
    verdict = GraphReplayVerdict(**row["verdict"])
    retained, incumbent = _graph_results(route.anchor, evidence.references, verdict, row["outcomes"], max_losses,
                                         evidence=evidence)
    object.__setattr__(binding, "_registration", registration)
    admitted = None
    if retained.accepted and incumbent.accepted:
        tape = session._prepared_graph(row["program"], proposal.goal, binding.capacity, 0.0, bytearray(),
                                       Workspace(0, binding.capacity))
        admitted = _AdmittedGraph(tape, tuple(manifest for _, manifest, _ in registration.experts))
    return retained, incumbent, admitted


def _graph_results(anchor: str, references: tuple[Ref, ...], verdict: GraphReplayVerdict,
                   outcomes: bytes | bytearray, max_losses: int, *,
                   evidence: _IndexedEvidence | None = None) -> tuple[ReplayResult, ReplayResult]:
    if len(outcomes) != len(references):
        raise RuntimeError("graph replay did not score every retained case")
    scored = evidence.outcomes if evidence is not None and outcomes == evidence.bits else tuple(map(bool, outcomes))
    return (
        ReplayResult(anchor, references, scored, verdict.retained_losses, verdict.retained_wins,
                     verdict.retained_losses <= max_losses),
        ReplayResult(anchor, references, scored, verdict.current_losses, verdict.current_wins,
                     verdict.current_losses <= max_losses),
    )
