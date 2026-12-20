"""Batch API for trusted native experts. Streams retain working memory across batches."""

from __future__ import annotations

import os
from array import array
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Callable, Iterable, NamedTuple, Sequence, TypedDict, TypeVar

from nca import native
from nca.abi import Contract, Module, TypeId, seq_type

if TYPE_CHECKING:
    from nca.planner import MapPlanner, Plan


@dataclass(frozen=True, slots=True)
class Expert:
    """A trusted shared library implementing nca_step_v1, with a positive integer cost."""

    library: Path
    input_type: str
    output_type: str
    cost: int = 1


Step = Callable[[memoryview, memoryview, memoryview, memoryview], int]
"""A step as Elisa calls a Python expert's: ``step(input, previous, output, confidence)``."""


@dataclass(frozen=True, slots=True)
class HostedExpert:
    """An expert whose step is a Python callable, which Elisa calls as it calls a library's ``nca_step_v1`` (§93.5).

    ``step`` reads the input and the answer before, writes its answer at the start of ``output`` and its
    confidence in ``confidence[0]``, and returns the answer's length: nought to abstain, below nought for a failure.
    Each view is a typed ``memoryview`` of a copy; ``output`` and ``confidence`` are copied back when the step
    returns without raising. Elisa charges ``cost`` to the budget as it does a library's.
    """

    step: Step
    input_type: str
    output_type: str
    cost: int = 1


@dataclass(frozen=True, slots=True)
class Manifest:
    """A versioned, trusted contribution to the synchronous episode ABI."""

    name: str
    version: str
    expert: Expert
    effects: frozenset[str]
    abi: int = 1

    def __post_init__(self) -> None:
        if self.abi != 1:
            raise ValueError(f"unsupported native expert ABI {self.abi}")
        if not self.name or not self.version or not self.expert.input_type or not self.expert.output_type:
            raise ValueError("native manifests need a name, version and both type identifiers")
        if type(self.expert.cost) is not int or not 0 < self.expert.cost < 2**63:
            raise ValueError("native costs must be positive signed 64-bit integers")
        if not isinstance(self.effects, frozenset) or not all(isinstance(e, str) and e for e in self.effects):
            raise ValueError("effects must be a frozen set of nonempty identifiers")


_Provider = TypeVar("_Provider", bound=Callable[..., object])
_GraphResult = TypeVar("_GraphResult")


def provides(*manifests: Manifest) -> Callable[[_Provider], _Provider]:
    """Attach native manifests to a package installer without changing its public signature."""
    def register(provider: _Provider) -> _Provider:
        if hasattr(provider, "__nca_native__"):
            raise ValueError("native contributions already registered")
        setattr(provider, "__nca_native__", manifests)
        return provider

    return register


def discover(*packages: str, allow: frozenset[str] = frozenset()) -> dict[str, Manifest]:
    """Resolve installed declarations without opening libraries. Effects are opt-in."""
    from nca.registration import contributions

    providers = contributions()
    missing = set(packages).difference(entry.name for entry in providers)
    if missing:
        raise LookupError(f"unknown packages: {sorted(missing)}")
    found: dict[str, Manifest] = {}
    for entry in providers:
        if packages and entry.name not in packages:
            continue
        for manifest in getattr(entry.load(), "__nca_native__", ()):
            if not isinstance(manifest, Manifest):
                raise TypeError(f"invalid native manifest from {entry.name}")
            if manifest.name in found:
                raise ValueError(f"duplicate native expert {manifest.name}")
            if not manifest.effects <= allow:
                raise PermissionError(f"ungranted effects for {manifest.name}")
            found[manifest.name] = manifest
    return found


@dataclass(frozen=True, slots=True)
class Route:
    """Registration indices in invocation order, with their exact total price."""

    cost: int
    indices: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class Packed:
    """Borrow contiguous bytes and signed 64-bit exclusive ends during a call.

    Views may be read-only. Keep both inputs stable and disjoint from outputs.
    """

    data: bytes | bytearray | memoryview
    ends: array[int] | memoryview


class Result(NamedTuple):
    """Packed outputs. A choice of -1 means no invocation, a length of zero no acceptance.

    A named tuple rather than a frozen dataclass: it is built once a batch, and a frozen
    dataclass costs more than twice as much to build.
    """

    spent: int
    attempts: int
    accepted: int
    choices: array[int]
    lengths: array[int]
    capacity: int
    storage: bytearray

    def value(self, index: int) -> memoryview | None:
        """Borrow the accepted bytes at a step, without copying."""
        length = self.lengths[index]
        if not length:
            return None
        offset = (index % len(self.lengths)) * self.capacity
        return memoryview(self.storage)[offset:offset + length].toreadonly()


class Workspace:
    """Reusable result buffers. Every use invalidates previous results backed by them."""

    __slots__ = ("_storage", "_choices", "_lengths", "_counters")

    def __init__(self, steps: int, capacity: int) -> None:
        if steps < 0 or capacity <= 0:
            raise ValueError("expected nonnegative steps and positive capacity")
        self._storage = bytearray(steps * capacity)
        self._lengths = array("q", [0]) * steps
        self._choices = array("q", [0]) * steps
        self._counters: array[int] | None = None

    def _check(self, steps: int, capacity: int) -> None:
        if len(self._lengths) != steps or len(self._storage) < steps * capacity:
            raise ValueError("workspace does not fit this batch")


class _Episode(TypedDict):
    input_type: int
    output_type: int
    budget: int
    capacity: int
    confidence: float


class Session:
    """Preserve native evidence buffers between independent episodes in registration order."""

    def __init__(self, experts: Sequence[Expert]) -> None:
        module = native.load("episodes")
        if module is None:
            raise RuntimeError("Native episodes require an enabled, compiled episodes extension")
        self._run = module.run
        self._run_witness = getattr(module, "run_witness", None)
        self._run_prepared_witness = getattr(module, "run_prepared_witness", None)
        self._run_prepared_witness_batches = getattr(module, "run_prepared_witness_batches", None)
        self._empty_state = array("q")
        self._empty_carry = bytearray()
        self._plan = module.plan
        # Experts are packed as the kernel reads them: NUL-terminated paths laid end to end, and
        # for each expert the end of its path, its input and output type handles and its cost.
        self._types: dict[str, int] = {}
        self._paths = bytearray()
        self._columns = array("q")
        for item in experts:
            self._paths += native.library_path(item.library)
            self._columns.extend((len(self._paths), self._type(item.input_type), self._type(item.output_type),
                                  item.cost))
        self._confirmed = array("q", [0]) * len(experts)
        self._paid = array("d", [0.0]) * len(experts)
        # The kernel leaves each batch's spend, attempts and acceptances here.
        self._counters = array("q", [0, 0, 0])
        # The episode record of the latest batch, reused while its terms stay the same.
        self._episode: tuple[tuple[object, ...], _Episode] | None = None

    def _type(self, name: str) -> int:
        return self._types.setdefault(name, len(self._types)) if name else -1

    def _handles(self, input_type: str, output_type: str) -> tuple[int, int]:
        """Handles for the types asked for. A type no expert has gets a handle past them all, the same
        for the same name; the kernel refuses an empty name, given -1."""
        known = self._types
        source = known.get(input_type, len(known)) if input_type else -1
        target = known.get(output_type, len(known) + (output_type != input_type)) if output_type else -1
        return source, target

    def _record(self, input_type: str, output_type: str, capacity: int, budget: int,
                confidence: float) -> _Episode:
        terms = (input_type, output_type, capacity, budget, confidence)
        if self._episode is None or self._episode[0] != terms:
            self._episode = terms, self._new_record(*terms)
        return self._episode[1]

    def _new_record(self, input_type: str, output_type: str, capacity: int, budget: int,
                    confidence: float) -> _Episode:
        source, target = self._handles(input_type, output_type)
        return dict(input_type=source, output_type=target, capacity=capacity, budget=budget,
                    confidence=confidence)

    def plan(self, input_type: str, output_type: str, *, budget: int) -> Route | None:
        """Find a minimum-cost typed chain without opening any expert libraries."""
        result = self._plan(self._paths, self._columns, *self._handles(input_type, output_type), budget)
        if result["cost"] < 0:
            return None
        return Route(result["cost"], tuple(result["indices"]))

    def evidence(self, index: int) -> tuple[int, float]:
        """Read the number of observed rewards and their sum for one expert."""
        return self._confirmed[index], self._paid[index]

    def run(self, observations: Sequence[bytes] | Packed, *, input_type: str, output_type: str,
            capacity: int, budget: int, confidence: float, feedback: Sequence[float],
            workspace: Workspace | None = None, minimum_cost: bool = False,
            intermediate_capacity: int | None = None) -> Result:
        """Run one batch with -1 for missing feedback and [0, 1] for observed rewards.

        Minimum-cost mode plans once per batch. Multi-expert routes require missing
        feedback. Intermediate spans default to the final output capacity.
        """
        return self._batch(self._empty_state, self._empty_carry, observations, input_type,
                           output_type, capacity, budget, confidence, feedback, workspace,
                           minimum_cost, intermediate_capacity)

    def stream(self, *, input_type: str, output_type: str, capacity: int, budget: int,
               confidence: float, minimum_cost: bool = False,
               intermediate_capacity: int | None = None) -> Stream:
        """Start an episode with one budget across successive batches."""
        return Stream(self, input_type, output_type, capacity, budget, confidence,
                      minimum_cost, intermediate_capacity)

    def _batch(self, state: array[int], carry: bytearray, observations: Sequence[bytes] | Packed,
               input_type: str, output_type: str, capacity: int, budget: int, confidence: float,
               feedback: Sequence[float], workspace: Workspace | None, minimum_cost: bool,
               intermediate_capacity: int | None,
               witness: tuple[memoryview, memoryview] | None = None) -> Result:
        if capacity <= 0:
            raise ValueError("capacity must be positive")
        if isinstance(observations, Packed):
            data, ends = observations.data, observations.ends
            messages: Sequence[bytes] = ()
            count = len(ends)
        else:
            data, ends = b"", array("q")
            messages = observations
            count = len(messages)
        if workspace is None:
            workspace = Workspace(count, capacity)
        workspace._check(count, capacity)
        storage, lengths, choices = workspace._storage, workspace._lengths, workspace._choices
        options = self._record(input_type, output_type, capacity, budget, confidence)
        intermediate = capacity if intermediate_capacity is None else intermediate_capacity
        counters = self._counters
        if witness is None:
            self._run(state, carry, minimum_cost, intermediate, self._paths, self._columns, self._confirmed,
                      self._paid, options, messages, data, ends, feedback, storage, lengths, choices, counters)
        else:
            if self._run_witness is None:
                raise RuntimeError("Packed witnesses require an episodes extension with run_witness")
            given, row = witness
            self._run_witness(state, carry, given, row, intermediate, self._paths, self._columns,
                              self._confirmed, self._paid, options, messages, data, ends, feedback,
                              storage, lengths, choices, counters)
        spent, attempts, accepted = counters
        return Result(spent, attempts, accepted, choices, lengths, capacity, storage)


class PlannedSession:
    """Execute packed planner witnesses with their own native expert catalog.

    All entries use the synchronous unary ABI and exact ground contracts.
    Indices in a packed witness are local to this registration order.
    """

    def __init__(self, entries: Sequence[tuple[Module, Expert]], types: Iterable[TypeId]) -> None:
        from nca.planner import MapPlanner

        modules, experts = [], []
        for module, expert in entries:
            contract = module.manifest.contract
            if (contract.slots or contract.variables or contract.inputs != (expert.input_type,)
                    or contract.output != expert.output_type):
                raise ValueError("planned episodes require exact unary native expert contracts")
            modules.append(module)
            experts.append(expert)
        self._planner = MapPlanner(modules, types)
        self._session = Session(experts)

    @property
    def planner(self) -> MapPlanner:
        """The planner installed in native expert registration order."""
        return self._planner

    def run(self, row: int, observations: Sequence[bytes] | Packed, *,
            input_type: str, output_type: str, capacity: int, budget: int,
            confidence: float, feedback: Sequence[float], workspace: Workspace | None = None,
            intermediate_capacity: int | None = None) -> Result:
        """Run one witness from the latest successful planner batch.

        A missing witness makes no calls. A given-only witness forwards
        the observation with no expert and requires missing feedback.
        """
        session, planner = self._session, self._planner
        witness = (planner.type_tokens(input_type), planner.witness(row))
        return session._batch(session._empty_state, session._empty_carry, observations, input_type,
                              output_type, capacity, budget, confidence, feedback, workspace,
                              False, intermediate_capacity, witness)

    def prepare(self, row: int, *, steps: int, input_type: str, output_type: str, capacity: int,
                budget: int, confidence: float, workspace: Workspace | None = None,
                intermediate_capacity: int | None = None) -> PreparedChain:
        """Snapshot one witness of the latest planner batch and its terms for repeated batches."""
        session = self._session
        if steps < 0 or capacity <= 0:
            raise ValueError("expected nonnegative steps and positive capacity")
        if workspace is None:
            workspace = Workspace(steps, capacity)
        workspace._check(steps, capacity)
        planner = self._planner
        return PreparedChain(session, planner.type_tokens(input_type), planner.witness(row),
                             session._new_record(input_type, output_type, capacity, budget, confidence), capacity,
                             capacity if intermediate_capacity is None else intermediate_capacity, workspace)

    def evidence(self, index: int) -> tuple[int, float]:
        """Read reward evidence for the expert at this catalog index."""
        return self._session.evidence(index)


class PreparedChain:
    """One planned witness with fixed terms and reusable buffers, for independent batches.

    Later planning does not change it, and it shares expert evidence with its session. Results
    describe the latest batch and share the workspace's buffers.
    """

    __slots__ = ("_capacity", "_call", "_run_batches", "_before", "_after", "__weakref__")

    def __init__(self, session: Session, given: array[int] | memoryview, witness: array[int] | memoryview,
                 episode: _Episode, capacity: int, intermediate: int, workspace: Workspace) -> None:
        self._capacity = capacity
        # Snapshot both borrowed rows directly into the owned program. The
        # argument tuples below retain only the buffers needed during execution.
        program = array("q", (episode["input_type"], episode["output_type"], episode["budget"],
                              episode["capacity"], intermediate, len(given)))
        for row in (given, witness):
            if isinstance(row, memoryview) and row.format == "q" and row.c_contiguous and row.ndim == 1:
                program.frombytes(row.cast("B"))
            else:
                program.extend(row)
        if session._run_prepared_witness is None:
            raise RuntimeError("prepared witness execution is unavailable")
        self._call = session._run_prepared_witness
        self._run_batches = session._run_prepared_witness_batches
        self._before = (program, episode["confidence"], session._paths, session._columns,
                        session._confirmed, session._paid)
        self._after = (workspace._storage, workspace._lengths, workspace._choices, session._counters)

    def run(self, observations: Packed, feedback: Sequence[float]) -> Result:
        """Run one packed batch with -1 for missing feedback and [0, 1] for observed rewards."""
        storage, lengths, choices, counters = after = self._after
        self._call(*self._before, observations.data, observations.ends, feedback, *after)
        spent, attempts, accepted = counters
        return Result(spent, attempts, accepted, choices, lengths, self._capacity, storage)

    def run_batches(self, observations: Packed, batch_ends: array[int] | memoryview, feedback: Sequence[float],
                    workspace: Workspace, *, counters: array[int] | None = None) -> array[int]:
        """Run consecutive independent batches in one native call, as repeated ``run`` calls would.

        ``batch_ends`` are cumulative observation counts. Each batch has its own budget, and
        evidence from one batch is seen by the next. Returns each batch's spent, attempts and
        accepted counts; the outputs of every batch are left in ``workspace``, which must fit
        all the observations. Supply a disjoint signed 64-bit counter array
        with three entries per batch to reuse it across calls.
        """
        if self._run_batches is None:
            raise RuntimeError("batched witness execution is unavailable")
        steps = len(observations.ends)
        workspace._check(steps, self._capacity)
        if counters is None:
            counters = array("q", [0]) * (3 * len(batch_ends))
        self._run_batches(*self._before, observations.data,
                          observations.ends, batch_ends, feedback,
                          workspace._storage if len(workspace._storage) == steps * self._capacity else
                          memoryview(workspace._storage)[:steps * self._capacity], workspace._lengths,
                          workspace._choices, counters)
        return counters


@dataclass(frozen=True, slots=True)
class PortExpert:
    """Native implementation of a planning contract, using ABI v2 by default."""

    library: Path
    cost: int = 1
    abi: int = 2


class _ExplicitGraph(NamedTuple):
    goal: TypeId
    episode: dict[str, int | float]
    witness: array[int]
    invocations: int


def _raise_graph_limit(variant: str, budget: int, cost_budget: int | None) -> None:
    from nca.runtime import BudgetExceeded

    if variant == "InvocationLimit":
        raise BudgetExceeded(f"budget of {budget} invocations exhausted")
    if variant == "PriceLimit" and cost_budget is not None and cost_budget < (1 << 63) - 1:
        raise BudgetExceeded(f"cost budget of {cost_budget} exhausted")
    if variant in {"ResourceLimit", "PriceLimit"}:
        raise ValueError("explicit graph exceeds its native tape or price limit")


_EMPTY_GRAPH_CONTRACTS: dict[str, tuple[int, ...]] = dict(arities=(), patterns=(), ends=(), costs=())


class GraphSession:
    """Execute packed plans with ordered native input ports.

    Each observation has one nonempty byte span for every declared input
    type, in order. The same type can feed several ports through repeated
    plan edges. Each application occurrence runs separately.
    """

    def __init__(self, entries: Sequence[tuple[Module, PortExpert]],
                 inputs: Sequence[TypeId], outputs: Iterable[TypeId], *,
                 allow: frozenset[str] | None = None) -> None:
        from nca.effects import check_effects, effect_scope
        from nca.planner import MapPlanner

        kernel = native.load("episodes")
        run = getattr(kernel, "run_graph", None)
        if run is None:
            raise RuntimeError("Graph execution requires a native episodes extension with run_graph")
        if len(set(inputs)) != len(inputs):
            raise ValueError("graph observations require distinct input types")
        types = [*inputs, *outputs]
        modules: list[Module] = []
        polymorphic = False
        self._all_pure = True
        with effect_scope(allow):
            for module, implementation in entries:
                manifest = module.manifest
                contract = manifest.contract
                if contract.slots:
                    raise ValueError("graph execution requires expert contracts without slots")
                if implementation.abi != 2 and (implementation.abi != 1 or len(contract.inputs) != 1):
                    raise ValueError("native graphs require ABI v2 or a unary ABI v1 expert")
                if type(implementation.cost) is not int or not 0 < implementation.cost < 2**63:
                    raise ValueError("native costs must be positive signed 64-bit integers")
                check_effects(manifest.effects)
                self._all_pure &= manifest.effects == frozenset()
                polymorphic |= bool(contract.variables)
                if not contract.variables:
                    types.extend((*contract.inputs, contract.output))
                modules.append(module)
        self._planner = MapPlanner(modules, types)
        self._input_types = tuple(inputs)
        self._run = run
        handle = self._planner.type_handle
        paths = tuple(os.fspath(implementation.library.resolve()) for _, implementation in entries)
        self._experts: tuple[dict[str, object], ...] = ()
        self._contracts: dict[str, object] | None = None
        if polymorphic:
            arities, patterns, ends = self._planner.contract_columns()
            self._contracts = dict(arities=arities, patterns=patterns, ends=ends,
                                   costs=tuple(implementation.cost for _, implementation in entries))
        else:
            self._experts = tuple(dict(
                library=library,
                inputs=tuple(handle(t) for t in module.manifest.contract.inputs),
                output=handle(module.manifest.contract.output), cost=implementation.cost,
                abi=implementation.abi,
            ) for (module, implementation), library in zip(entries, paths, strict=True))
        self._givens = tuple(dict(handle=handle(t), tokens=tuple(self._planner.type_tokens(t))) for t in inputs)
        self._prepare = getattr(kernel, "prepare_graph", None)
        self._prepare_typed = getattr(kernel, "prepare_typed_graph", None)
        self._prepare_explicit = getattr(kernel, "prepare_explicit_graph", None)
        self._prepare_explicit_typed = getattr(kernel, "prepare_explicit_typed_graph", None)
        self._episode_error = kernel.EpisodeError
        self._prepare_graph_maps = getattr(kernel, "prepare_graph_maps", None)
        self._run_graph_maps = getattr(kernel, "run_graph_maps", None)
        self._run_prepared = getattr(kernel, "run_prepared_graph", None)
        self._prepare_map = getattr(kernel, "prepare_sequence_map", None)
        self._prepare_typed_map = getattr(kernel, "prepare_typed_sequence_map", None)
        self._run_map = getattr(kernel, "run_sequence_map", None)
        self._prepare_computed = getattr(kernel, "prepare_computed_map", None)
        self._prepare_typed_computed = getattr(kernel, "prepare_typed_computed_map", None)
        self._prepare_nested_computed = getattr(kernel, "prepare_nested_computed_map", None)
        self._run_computed = getattr(kernel, "run_computed_map", None)
        self._prepare_nested = getattr(kernel, "prepare_nested_map", None)
        self._run_nested = getattr(kernel, "run_nested_map", None)
        self._prepare_inner_computed = getattr(kernel, "prepare_inner_computed_map", None)
        self._run_inner_computed = getattr(kernel, "run_inner_computed_map", None)
        encoded_paths = bytearray()
        columns = array("q")
        for (module, implementation), library in zip(entries, paths, strict=True):
            path = os.fsencode(library)
            if not path or b"\0" in path:
                raise ValueError("native library paths must be nonempty without embedded NUL")
            encoded_paths.extend(path)
            encoded_paths.append(0)
            columns.extend((len(encoded_paths), len(module.manifest.contract.inputs),
                            implementation.cost, implementation.abi))
        self._paths = bytes(encoded_paths)
        self._call_columns = memoryview(columns).toreadonly()

    @property
    def planner(self) -> MapPlanner:
        """Plan using the same ordered registration catalog as execution."""
        return self._planner

    def _map_type(self, kind: TypeId, *, typed: bool = False) -> dict[str, object]:
        if self._contracts is None and not typed:
            return dict(handle=self._planner.type_handle(kind), tokens=self._planner.type_tokens(kind))
        # The typed tape compares tokens. Its singleton context has one handle.
        return dict(handle=0, tokens=self._planner.ground_tokens(kind))

    def _pattern_catalog(self) -> dict[str, object]:
        if self._contracts is not None:
            return self._contracts
        arities, patterns, ends = self._planner.contract_columns()
        return dict(arities=arities, patterns=patterns, ends=ends,
                    costs=tuple(self._call_columns[2::4]))

    def prepare(self, row: int, *, steps: int, output_type: TypeId, capacity: int,
                budget: int, confidence: float, scratch: bytearray,
                workspace: Workspace | None = None, intermediate_capacity: int | None = None,
                tape_cells: int = 1 << 20) -> PreparedGraph:
        """Compile a snapshot of a witness for execution across changing batches."""
        return self._prepare_witness(row, steps=steps, output_type=output_type,
                                     capacity=capacity, budget=budget, confidence=confidence, scratch=scratch,
                                     workspace=workspace, intermediate_capacity=intermediate_capacity,
                                     tape_cells=tape_cells)

    def prepare_plan(self, plan: Plan, *, steps: int, capacity: int, budget: int,
                     confidence: float, scratch: bytearray, cost_budget: int | None = None,
                     intermediate_capacity: int | None = None, tape_cells: int = 1 << 20) -> PreparedGraph:
        """Compile an explicit plan with its exact modules and input positions.

        ``budget`` bounds the number of applications per case, including each
        occurrence of a shared subtree. ``cost_budget`` bounds native prices per
        case. The prepared graph checks both constraints before it can run.
        """
        from nca.planner.terms import plan_postorder

        return self._prepare_plan_nodes(tuple(plan_postorder(plan)), steps=steps, capacity=capacity, budget=budget,
                                        confidence=confidence, scratch=scratch, cost_budget=cost_budget,
                                        intermediate_capacity=intermediate_capacity, tape_cells=tape_cells)

    def _prepare_plan_nodes(self, nodes: Sequence[Plan], *, steps: int, capacity: int, budget: int,
                            confidence: float, scratch: bytearray, cost_budget: int | None = None,
                            intermediate_capacity: int | None = None, tape_cells: int = 1 << 20) -> PreparedGraph:
        if steps < 0:
            raise ValueError("expected nonnegative steps and positive capacity")
        proposal = self._explicit_plan(nodes, capacity=capacity, budget=budget, confidence=confidence,
                                       cost_budget=cost_budget, intermediate_capacity=intermediate_capacity,
                                       tape_cells=tape_cells)
        try:
            if self._contracts is None and self._prepare_explicit is not None:
                words = self._prepare_explicit(self._experts, self._givens, proposal.episode,
                                               proposal.witness, proposal.invocations, steps)
            elif self._contracts is not None and self._prepare_explicit_typed is not None:
                words = self._prepare_explicit_typed(self._contracts, self._givens, proposal.episode,
                                                     self._planner.type_tokens(proposal.goal), proposal.witness,
                                                     proposal.invocations, steps)
            else:
                raise RuntimeError("Explicit graph preparation requires an updated episodes extension")
        except self._episode_error as error:
            _raise_graph_limit(error.variant, budget, cost_budget)
            raise
        return self._prepared_graph(words, proposal.goal, capacity, confidence, scratch, Workspace(steps, capacity))

    def _explicit_plan(self, nodes: Sequence[Plan], *, capacity: int, budget: int, confidence: float,
                       cost_budget: int | None, intermediate_capacity: int | None, tape_cells: int) -> _ExplicitGraph:
        from nca.planner.graph_witness import explicit_graph_witness
        from nca.planner.terms import output_type

        if type(budget) is not int or budget < 0:
            raise ValueError("budget must be a nonnegative integer")
        if type(tape_cells) is not int or not 0 <= tape_cells < 1 << 63:
            raise ValueError("tape_cells must be a nonnegative signed integer")
        if cost_budget is not None and (type(cost_budget) is not int or cost_budget < 0):
            raise ValueError("cost_budget must be a nonnegative integer")
        if capacity <= 0:
            raise ValueError("expected nonnegative steps and positive capacity")
        if self._run_prepared is None:
            raise RuntimeError("Prepared graph execution requires an updated episodes extension")
        goal = output_type(nodes[-1])
        witness = explicit_graph_witness(self._planner, self._input_types, nodes)
        signed_limit = (1 << 63) - 1
        price = signed_limit if cost_budget is None else min(signed_limit, cost_budget)
        intermediate = capacity if intermediate_capacity is None else intermediate_capacity
        options = dict(target=self._planner.type_handle(goal), budget=price, confidence=confidence,
                       capacity=capacity, intermediate_capacity=intermediate, tape_cells=tape_cells)
        return _ExplicitGraph(goal, options, witness, min(budget, signed_limit))

    def _indexed_proposal(self, proposal: _ExplicitGraph) -> dict[str, object]:
        return dict(experts=self._experts, contracts=self._contracts or _EMPTY_GRAPH_CONTRACTS,
                    target=() if self._contracts is None else self._planner.type_tokens(proposal.goal),
                    givens=self._givens, episode=proposal.episode, witness=proposal.witness,
                    invocations=proposal.invocations, paths=self._paths, columns=self._call_columns)

    def _prepare_witness(self, witness: int | array[int] | memoryview, *, steps: int, output_type: TypeId, capacity: int,
                         budget: int, confidence: float, scratch: bytearray, workspace: Workspace | None = None,
                         intermediate_capacity: int | None = None, tape_cells: int = 1 << 20) -> PreparedGraph:
        if self._run_prepared is None:
            raise RuntimeError("Prepared graph execution requires an updated episodes extension")
        if steps < 0 or capacity <= 0:
            raise ValueError("expected nonnegative steps and positive capacity")
        if workspace is None:
            workspace = Workspace(steps, capacity)
        workspace._check(steps, capacity)
        if scratch is workspace._storage:
            raise ValueError("graph scratch and output buffers must be disjoint")
        intermediate = capacity if intermediate_capacity is None else intermediate_capacity
        options = dict(target=self._planner.type_handle(output_type), budget=budget,
                       confidence=confidence, capacity=capacity, intermediate_capacity=intermediate,
                       tape_cells=tape_cells)
        if isinstance(witness, int):
            witness = self._planner.witness(witness)
        if self._contracts is not None:
            if self._prepare_typed is None:
                raise RuntimeError("Polymorphic graph execution requires an updated episodes extension")
            words = self._prepare_typed(
                self._contracts, self._givens, options, self._planner.type_tokens(output_type), witness)
        else:
            if self._prepare is None:
                raise RuntimeError("Prepared graph execution requires an updated episodes extension")
            words = self._prepare(self._experts, self._givens, options, witness)
        return self._prepared_graph(words, output_type, capacity, confidence, scratch, workspace)

    def _prepared_graph(self, words: Sequence[int] | bytes, goal: TypeId, capacity: int, confidence: float,
                        scratch: bytearray, workspace: Workspace) -> PreparedGraph:
        program = memoryview(words).cast("q") if type(words) is bytes else memoryview(array("q", words)).toreadonly()
        return PreparedGraph(self._run_prepared, program, self._paths, self._call_columns,
                             confidence, capacity, scratch, workspace, all_pure=self._all_pure,
                             contract=Contract(self._input_types, goal))

    def prepare_sequence_map(self, row: int, *, input_element: TypeId, output_element: TypeId,
                             element_capacity: int, budget: int, confidence: float,
                             scratch: bytearray, storage: bytearray,
                             intermediate_capacity: int | None = None,
                             tape_cells: int = 1 << 20) -> PreparedSequenceMap:
        """Prepare a map over one supplied sequence of typed values."""
        if self._run_map is None:
            raise RuntimeError("Sequence map execution requires an updated episodes extension")
        source = seq_type(input_element)
        if self._input_types != (source,):
            raise ValueError("the map source must be the supplied sequence type")
        if element_capacity <= 0:
            raise ValueError("expected a positive element capacity")
        intermediate = element_capacity if intermediate_capacity is None else intermediate_capacity
        element = self._map_type(input_element)
        target = self._planner.type_handle(output_element) if self._contracts is None else 0
        episode = dict(target=target, budget=budget,
                       confidence=confidence, capacity=element_capacity,
                       intermediate_capacity=intermediate, tape_cells=tape_cells)
        source_tokens = self._planner.type_tokens(source)
        witness = self._planner.witness(row)
        if self._contracts is None:
            if self._prepare_map is None:
                raise RuntimeError("Sequence map execution requires an updated episodes extension")
            words = self._prepare_map(self._experts, element, source_tokens, episode, witness)
        else:
            if self._prepare_typed_map is None:
                raise RuntimeError("Polymorphic map execution requires an updated episodes extension")
            words = self._prepare_typed_map(self._contracts, element, source_tokens, episode,
                                            self._planner.ground_tokens(output_element), witness)
        program = array("q", words)
        return PreparedSequenceMap(self._run_map, memoryview(program).toreadonly(),
                                   self._paths, self._call_columns, confidence, scratch, storage)

    def prepare_computed_map(self, row: int, *, input_element: TypeId, output_element: TypeId,
                             element_capacity: int, budget: int, confidence: float,
                             scratch: bytearray, sequence: bytearray, storage: bytearray,
                             intermediate_capacity: int | None = None,
                             tape_cells: int = 1 << 20, nested: bool = False) -> PreparedComputedMap:
        """Prepare a source graph and a singleton body for a root map.

        The source executes once into the bounded sequence buffer. The body
        uses the remaining budget after source execution and sees only its
        current element. Scratch is reused between both stages.
        With nested=True, the body contains supplied-source maps and
        element_capacity bounds each final leaf.
        """
        if self._run_computed is None:
            raise RuntimeError("Computed map execution requires an updated episodes extension")
        if element_capacity <= 0 or len(sequence) < 8:
            raise ValueError("expected a positive element capacity and room for a sequence header")
        intermediate = element_capacity if intermediate_capacity is None else intermediate_capacity
        source = seq_type(input_element)
        element = self._map_type(input_element, typed=nested)
        sequence_type = self._map_type(source, typed=nested)
        target = self._planner.type_handle(output_element) if self._contracts is None and not nested else 0
        episode = dict(target=target, budget=budget,
                       confidence=confidence, capacity=element_capacity,
                       intermediate_capacity=intermediate, tape_cells=tape_cells)
        witness = self._planner.witness(row)
        if nested:
            if self._prepare_nested_computed is None:
                raise RuntimeError("Nested computed maps require an updated episodes extension")
            words = self._prepare_nested_computed(
                self._pattern_catalog(), self._givens, element, sequence_type, len(sequence), episode,
                self._planner.ground_tokens(output_element), witness)
        elif self._contracts is None:
            if self._prepare_computed is None:
                raise RuntimeError("Computed map execution requires an updated episodes extension")
            words = self._prepare_computed(self._experts, self._givens, element, sequence_type,
                                           len(sequence), episode, witness)
        else:
            if self._prepare_typed_computed is None:
                raise RuntimeError("Polymorphic computed maps require an updated episodes extension")
            words = self._prepare_typed_computed(
                self._contracts, self._givens, element, sequence_type, len(sequence), episode,
                self._planner.ground_tokens(output_element), witness)
        program = array("q", words)
        return PreparedComputedMap(self._run_computed, memoryview(program).toreadonly(),
                                   self._paths, self._call_columns, confidence, scratch, sequence, storage)

    def prepare_nested_map(self, row: int, *, output_type: TypeId, leaf_capacity: int,
                           budget: int, confidence: float, scratch: bytearray,
                           storage: bytearray, intermediate_capacity: int | None = None,
                           tape_cells: int = 1 << 20) -> PreparedSequenceMap:
        """Prepare nested maps whose source at every level is supplied by that scope."""
        if self._prepare_nested is None or self._run_nested is None:
            raise RuntimeError("Nested map execution requires an updated episodes extension")
        if len(self._input_types) != 1 or leaf_capacity <= 0:
            raise ValueError("expected one input type and positive leaf capacity")
        intermediate = leaf_capacity if intermediate_capacity is None else intermediate_capacity
        options = dict(target=0, budget=budget, confidence=confidence, capacity=leaf_capacity,
                       intermediate_capacity=intermediate, tape_cells=tape_cells)
        program = array("q", self._prepare_nested(
            self._pattern_catalog(), self._planner.type_tokens(self._input_types[0]),
            self._planner.type_tokens(output_type), options, self._planner.witness(row)))
        return PreparedSequenceMap(self._run_nested, memoryview(program).toreadonly(),
                                   self._paths, self._call_columns, confidence, scratch, storage)

    def prepare_graph_maps(self, row: int, *, steps: int, output_type: TypeId, capacity: int,
                           budget: int, confidence: float, scratch: bytearray, map_scratch: bytearray,
                           map_capacity: int, source_capacity: int, leaf_capacity: int,
                           workspace: Workspace | None = None, intermediate_capacity: int | None = None,
                           tape_cells: int = 1 << 20) -> PreparedGraph:
        """Prepare a graph whose expert arguments may be the results of maps.

        Scratch holds the observation and the intermediate graph values,
        including one map_capacity slot per map occurrence. Map scratch is
        shared across source and body graphs. Source and leaf capacities
        bound the source frame and each final mapped element.
        """
        if self._prepare_graph_maps is None or self._run_graph_maps is None:
            raise RuntimeError("Graph maps require an updated episodes extension")
        if steps < 0 or capacity <= 0:
            raise ValueError("expected nonnegative steps and positive capacity")
        if workspace is None:
            workspace = Workspace(steps, capacity)
        workspace._check(steps, capacity)
        storage = workspace._storage
        if scratch is storage or map_scratch is storage or scratch is map_scratch:
            raise ValueError("graph arena, map scratch and output buffers must be disjoint")
        intermediate = capacity if intermediate_capacity is None else intermediate_capacity
        episode = dict(target=0, budget=budget, confidence=confidence, capacity=capacity,
                       intermediate_capacity=intermediate, tape_cells=tape_cells)
        sequence = self._planner.ground_tokens(seq_type(output_type))[0]
        program = array("q", self._prepare_graph_maps(
            self._pattern_catalog(), self._givens, sequence, self._planner.type_tokens(output_type),
            episode, map_capacity, source_capacity, leaf_capacity, self._planner.witness(row)))
        return PreparedGraph(self._run_graph_maps, memoryview(program).toreadonly(), self._paths,
                             self._call_columns, confidence, capacity, scratch, workspace,
                             map_scratch=map_scratch, all_pure=self._all_pure,
                             contract=Contract(self._input_types, output_type))

    def prepare_inner_computed_map(self, row: int, *, input_element: TypeId, output_element: TypeId,
                                   element_capacity: int, source_capacity: int, inner_capacity: int,
                                   budget: int, confidence: float, scratch: bytearray, storage: bytearray,
                                   intermediate_capacity: int | None = None, tape_cells: int = 1 << 20,
                                   nested: bool = False) -> PreparedSequenceMap:
        """Prepare a supplied outer map with one computed sequence per outer element.

        Types refer to the inner map's elements. Source and inner capacities
        bound the complete produced and mapped frames for one outer item.
        All items share the episode budget. With nested=True, the inner body
        can contain additional supplied maps and element_capacity bounds a leaf.
        """
        if self._prepare_inner_computed is None or self._run_inner_computed is None:
            raise RuntimeError("Computed inner maps require an updated episodes extension")
        if len(self._input_types) != 1 or element_capacity <= 0:
            raise ValueError("expected one input type and positive element capacity")
        intermediate = element_capacity if intermediate_capacity is None else intermediate_capacity
        options = dict(target=0, budget=budget, confidence=confidence, capacity=element_capacity,
                       intermediate_capacity=intermediate, tape_cells=tape_cells)
        program = array("q", self._prepare_inner_computed(
            self._pattern_catalog(), self._planner.type_tokens(self._input_types[0]),
            self._map_type(input_element, typed=True), self._map_type(seq_type(input_element), typed=True),
            source_capacity, inner_capacity, options, self._planner.ground_tokens(output_element),
            self._planner.witness(row), nested))
        return PreparedSequenceMap(self._run_inner_computed, memoryview(program).toreadonly(), self._paths,
                                   self._call_columns, confidence, scratch, storage)

    def run(self, row: int, observations: Packed, *, steps: int, output_type: TypeId,
            capacity: int, budget: int, confidence: float, scratch: bytearray,
            workspace: Workspace | None = None, intermediate_capacity: int | None = None,
            tape_cells: int = 1 << 20) -> Result:
        """Execute one packed witness for each observation in a batch.

        Scratch holds the input row and one slot per intermediate application
        occurrence. Packed byte ends delimit individual ports across all rows.
        A plan with no inputs takes an empty payload and an explicit row count.
        """
        if steps < 0 or capacity <= 0:
            raise ValueError("expected nonnegative steps and positive capacity")
        if workspace is None:
            workspace = Workspace(steps, capacity)
        workspace._check(steps, capacity)
        storage, lengths, choices = workspace._storage, workspace._lengths, workspace._choices
        if self._contracts is not None:
            return self.prepare(row, steps=steps, output_type=output_type, capacity=capacity,
                                budget=budget, confidence=confidence, scratch=scratch,
                                workspace=workspace, intermediate_capacity=intermediate_capacity,
                                tape_cells=tape_cells).run(observations)
        intermediate = capacity if intermediate_capacity is None else intermediate_capacity
        options = dict(target=self._planner.type_handle(output_type), budget=budget,
                       confidence=confidence, capacity=capacity, intermediate_capacity=intermediate,
                       tape_cells=tape_cells)
        outcome = self._run(self._experts, self._givens, options, self._planner.witness(row),
                            observations.data, observations.ends, scratch, storage, lengths, choices)
        return Result(**outcome, choices=choices, lengths=lengths, capacity=capacity, storage=storage)


class PreparedGraph:
    """A compiled native tape and reusable buffers for one batch shape.

    Results describe the latest successful batch. Its tape is independent
    of later replanning. Use separate instances and buffers for concurrency.
    """

    def __init__(self, execute: Callable[..., None], program: memoryview, paths: bytes,
                 columns: memoryview, confidence: float, capacity: int, scratch: bytearray,
                 workspace: Workspace, *, map_scratch: bytearray | None = None,
                 contract: Contract | None = None, all_pure: bool = False) -> None:
        self._all_pure = all_pure
        self._contract = contract
        self._execute = execute
        self._program = program
        self._paths = paths
        self._columns = columns
        self._confidence = confidence
        self._capacity = capacity
        self._scratch = scratch
        self._map_scratch = map_scratch
        self._workspace = workspace
        self._counters = array("q", [0, 0, 0])
        self._ready = False

    @property
    def contract(self) -> Contract | None:
        """The input and output types used to compile the graph."""
        return self._contract

    @property
    def capacity(self) -> int:
        return self._capacity

    @property
    def steps(self) -> int:
        return len(self._workspace._lengths)

    def run(self, observations: Packed) -> Result:
        """Execute one new batch and return its packed outputs and counters."""
        self.execute(observations)
        spent, attempts, accepted = self._counters
        workspace = self._workspace
        return Result(spent, attempts, accepted, workspace._choices, workspace._lengths, self._capacity,
                      workspace._storage)

    def execute(self, observations: Packed) -> None:
        """Overwrite reusable output buffers with one new packed batch."""
        self._ready = False
        workspace, data, scratch, mapping = self._workspace, observations.data, self._scratch, self._map_scratch
        if mapping is None:
            self._execute(self._program, self._paths, self._columns, self._confidence, data, observations.ends,
                          scratch, workspace._storage, workspace._lengths, workspace._choices, self._counters)
        else:
            self._execute(self._program, self._paths, self._columns, self._confidence, data, observations.ends,
                          scratch, mapping, workspace._storage, workspace._lengths, workspace._choices,
                          self._counters)
        self._ready = True

    def _execute_through(self, observations: Packed, execute: Callable[..., _GraphResult],
                         phase: array, *arguments: object) -> _GraphResult:
        """Run the prepared tape through a native consumer and preserve its graph result."""
        self._ready = False
        phase[0] = 0
        workspace = self._workspace
        try:
            if self._map_scratch is not None:
                return execute(self._program, self._paths, self._columns, self._confidence,
                               observations.data, observations.ends, self._scratch, self._map_scratch,
                               workspace._storage, workspace._lengths, workspace._choices, self._counters,
                               phase, *arguments)
            return execute(self._program, self._paths, self._columns, self._confidence,
                           observations.data, observations.ends, self._scratch, workspace._storage,
                           workspace._lengths, workspace._choices, self._counters, phase, *arguments)
        finally:
            self._ready = phase[0] >= 1

    def result(self) -> Result:
        """Inspect a successful execution without copying the output storage."""
        if not self._ready:
            raise RuntimeError("execute the prepared graph before inspecting results")
        spent, attempts, accepted = self._counters
        return Result(spent, attempts, accepted, self._workspace._choices, self._workspace._lengths,
                      self._capacity, self._workspace._storage)


@dataclass(frozen=True, slots=True)
class SequenceResult:
    """Execution totals and reusable storage for one encoded sequence."""

    spent: int
    attempts: int
    written: int
    storage: bytearray

    def value(self) -> memoryview | None:
        """Borrow the output value. An encoded empty sequence is eight bytes."""
        return memoryview(self.storage)[:self.written].toreadonly() if self.written else None


class PreparedSequenceMap:
    """A compiled singleton body evaluated independently for each sequence item.

    Output storage reserves 8 bytes for the count and 8 bytes plus the
    configured element capacity per item. Scratch is reused for each body.
    """

    def __init__(self, execute: Callable[..., None], program: memoryview, paths: bytes,
                 columns: memoryview, confidence: float, scratch: bytearray, storage: bytearray) -> None:
        if scratch is storage:
            raise ValueError("sequence scratch and output buffers must be disjoint")
        self._execute = execute
        self._program = program
        self._paths = paths
        self._columns = columns
        self._confidence = confidence
        self._scratch = scratch
        self._storage = storage
        self._counters = array("q", [0, 0, 0])

    def run(self, payload: bytes | bytearray | memoryview) -> SequenceResult:
        """Execute one framed sequence. The next run invalidates its output view."""
        counters = self._counters
        self._execute(self._program, self._paths, self._columns, self._confidence,
                      payload, self._scratch, self._storage, counters)
        return SequenceResult(counters[0], counters[1], counters[2], self._storage)


class PreparedComputedMap:
    """A native source and map body for one observation at a time."""

    def __init__(self, execute: Callable[..., None], program: memoryview, paths: bytes,
                 columns: memoryview, confidence: float, scratch: bytearray,
                 sequence: bytearray, storage: bytearray) -> None:
        if scratch is sequence or sequence is storage or scratch is storage:
            raise ValueError("computed map scratch, sequence and output buffers must be disjoint")
        self._execute = execute
        self._program = program
        self._paths = paths
        self._columns = columns
        self._confidence = confidence
        self._scratch = scratch
        self._sequence = sequence
        self._storage = storage
        self._counters = array("q", [0, 0, 0])

    def run(self, observation: Packed) -> SequenceResult:
        """Evaluate the source and map. The next run invalidates the output view."""
        payload = observation.data
        counters = self._counters
        self._execute(self._program, self._paths, self._columns, self._confidence,
                      payload, observation.ends, self._scratch, self._sequence, self._storage, counters)
        return SequenceResult(counters[0], counters[1], counters[2], self._storage)


class Stream:
    """One continuing episode. Streams of the same session share expert evidence."""

    def __init__(self, session: Session, input_type: str, output_type: str, capacity: int,
                 budget: int, confidence: float, minimum_cost: bool,
                 intermediate_capacity: int | None) -> None:
        if capacity <= 0 or budget < 0:
            raise ValueError("expected positive capacity and nonnegative budget")
        self._session = session
        self._input_type = input_type
        self._output_type = output_type
        self._budget = budget
        self._confidence = confidence
        self._minimum_cost = minimum_cost
        self._intermediate_capacity = intermediate_capacity
        self._state = array("q", [0, 0])
        self._carry = bytearray(capacity)

    @property
    def spent(self) -> int:
        """Total cost across successful batches."""
        return self._state[0]

    def run(self, observations: Sequence[bytes] | Packed, *, feedback: Sequence[float],
            workspace: Workspace | None = None) -> Result:
        """Advance the stream. Result counters describe only this batch."""
        return self._session._batch(
            self._state, self._carry, observations, self._input_type, self._output_type,
            len(self._carry), self._budget, self._confidence, feedback, workspace,
            self._minimum_cost, self._intermediate_capacity)
