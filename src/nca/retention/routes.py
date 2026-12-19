"""Immutable route snapshots with complete explicit-dependency replay (§43.5).

Opaque experts and resolvers remain pinned objects. Only explicit plan wiring is
rewritten; changing a hidden implementation requires a new outer expert version.
Experts, codecs and resolvers must not mutate active implementations or perform
irreversible actions during replay. This is not a host-language sandbox.
"""

from __future__ import annotations

import json
import math
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from functools import cached_property
from types import MappingProxyType
from typing import TYPE_CHECKING, Any

from nca.abi import Contract, Manifest, Message, Module, TypeId
from nca.evidence import EVALUATION, Issuers, trusted
from nca.evidence.trust import Trust
from nca.evidence.attestations import _issuer_allowed
from nca.memory import IndexedRecords, MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref, canonical, object_from
from nca.planner import Apply, Given, Map, Plan, output_type
from nca.planner.terms import plan_postorder
from nca.retention import (
    ReplayGate, ReplayResult, _Baseline, _EvaluationRow, _merge_baselines, _read_baseline, _replay_limits, _score_route,
)
from nca.retention.graph import (
    GraphReplayBinding, ReplayPayload, _AdmittedGraph, _IndexedEvidence, admit_indexed_candidate, exact_bytes, score_graph_route,
)
from nca.retention.sampled import SampledDecision, SampledGate
from nca.router import infer
from nca.runtime import Resolver, RiskLedger, execute
from nca.workspace import Workspace

if TYPE_CHECKING:
    from nca.episodes import PreparedGraph


@dataclass(frozen=True)
class ReplayContext:
    """Memory, trust policy and per-execution resources for guarded publication.

    This carries no permission grant: the caller still needs memory read access.
    Router replay restricts effects to memory reads plus explicitly listed effects.
    """

    memory: MemoryBackend
    issuers: Issuers
    max_cases: int
    budget: int
    cost_budget: float | None = None
    max_losses: int = 0
    effects: frozenset[str] = frozenset()
    sampler: SampledGate | None = None
    """Admit on fresh sampled cases (§43.7) instead of exact replay."""

    def __post_init__(self) -> None:
        if isinstance(self.effects, (str, bytes)):
            raise TypeError("replay effects must be a collection of identifiers")
        object.__setattr__(self, "effects", frozenset(self.effects))


@dataclass(frozen=True)
class ProtectedRoute:
    """A current plan with a stable retained-evaluation anchor, not a new content ID.

    The anchor names the original attested baseline. Codecs interpret contributor
    record types; both current and candidate routes are executed by the runtime.
    """

    anchor: str
    available: tuple[TypeId, ...]
    plan: Plan
    decode: Callable[[MemoryRecord], tuple[Sequence[Message], Any]]
    correct: Callable[[Any, Any], bool]
    resolver: Resolver | None = None
    graph_replay: GraphReplayBinding | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "available", tuple(self.available))
        if not isinstance(self.anchor, str) or not self.anchor:
            raise ValueError("protected route requires an evidence anchor")
        if self.graph_replay is not None:
            if self.correct is not exact_bytes or self.resolver is not None:
                raise ValueError("native graph replay requires exact byte scoring and a closed plan")
            if isinstance(self.decode, ReplayPayload) and self.available != (self.decode.input_type,):
                raise ValueError("replay payload type does not match the protected route")


def _rewrite(plan: Plan, changes: Mapping[int, Module], memo: dict[int, Plan]) -> Plan:
    for node in plan_postorder(plan):
        if id(node) in memo:
            continue
        result: Plan
        if isinstance(node, Given):
            result = node
        elif isinstance(node, Map):
            source, body = memo[id(node.source)], memo[id(node.body)]
            result = (
                node
                if source is node.source and body is node.body
                else replace(node, source=source, body=body)
            )
        else:
            module = changes.get(id(node.module), node.module)
            args = tuple(memo[id(child)] for child in node.args)
            slots = tuple(memo[id(child)] for child in node.slots)
            unchanged = module is node.module and all(
                a is b for a, b in zip((*args, *slots), (*node.args, *node.slots), strict=True)
            )
            result = node if unchanged else replace(node, module=module, args=args, slots=slots)
        memo[id(node)] = result
    return memo[id(plan)]


@dataclass(frozen=True)
class GuardedUpdate:
    previous: RouteCatalog
    catalog: RouteCatalog
    affected: tuple[str, ...]
    retained: ReplayGate
    current: ReplayGate
    sampled: SampledDecision | None = None
    """The sampled decision, when admission was sampled; exact gates are then empty."""

    @property
    def accepted(self) -> bool:
        if self.sampled is not None:
            return self.sampled.accepted
        return self.retained.accepted and self.current.accepted


@dataclass(frozen=True)
class _RetainedEvidence:
    """Share immutable bytes and their eviction index across inherited catalogs."""

    encoded: tuple[bytes, ...]
    _checked: dict[int, tuple[str, _EvaluationRow]] = field(default_factory=dict, init=False, repr=False, compare=False)
    _indexed: dict[tuple[int, ...], _IndexedEvidence] = field(default_factory=dict, init=False, repr=False, compare=False)

    def read(self, index: int) -> Attestation:
        attestation = object_from(json.loads(self.encoded[index]))
        if not isinstance(attestation, Attestation) or attestation.kind != EVALUATION:
            raise ValueError("expected a retained evaluation")
        return attestation

    def _verify_issuer(self, index: int, issuers: Issuers, cached: tuple[str, _EvaluationRow] | None) -> None:
        if isinstance(issuers, Trust):
            # Verification still consults current keys and scheme registrations.
            allowed = trusted(self.read(index), issuers)
        else:
            issuer = cached[0] if cached is not None else self.read(index).issuer
            allowed = _issuer_allowed(issuer, issuers)
        if not allowed:
            raise ValueError("replay requires trusted evaluation attestations")

    def baselines(self, positions: Sequence[int], issuers: Issuers, max_cases: int) -> dict[str, _Baseline]:
        staged: dict[int, tuple[str, _EvaluationRow]] = {}

        def checked() -> Iterator[_EvaluationRow]:
            for index in positions:
                cached = self._checked.get(index)
                self._verify_issuer(index, issuers, cached)
                if cached is None:
                    attestation = self.read(index)
                    cached = attestation.issuer, _read_baseline(attestation)
                    staged[index] = cached
                yield cached[1]

        merged = _merge_baselines(checked(), max_cases=max_cases, columns=True)
        self._checked.update(staged)
        return merged

    def indexed_baseline(self, anchor: str, positions: tuple[int, ...], issuers: Issuers, max_cases: int) -> _IndexedEvidence:
        cached = self._indexed.get(positions)
        if cached is None:
            cached = _IndexedEvidence.from_baseline(self.baselines(positions, issuers, max_cases)[anchor])
            self._indexed[positions] = cached
        else:
            for index in positions:
                self._verify_issuer(index, issuers, self._checked[index])
            if len(cached.references) > max_cases:
                raise ValueError("retained replay exceeds case budget")
        return cached

    @cached_property
    def records(self) -> tuple[tuple[str, tuple[Ref, ...]], ...]:
        evidence = []
        for index in range(len(self.encoded)):
            attestation = self.read(index)
            identity = attestation.claim["identity"]
            records = attestation.claim.get("records")
            if not isinstance(identity, str):
                raise ValueError("retained evaluation must name a route")
            if records is None:
                continue
            if not isinstance(records, list):
                raise ValueError("retained records must be a list")
            references: list[Ref] = []
            for reference in records:
                if not isinstance(reference, str):
                    raise ValueError("retained record references must be strings")
                references.append(reference)
            evidence.append((identity, tuple(references)))
        return tuple(evidence)

    @cached_property
    def references(self) -> frozenset[Ref]:
        return frozenset(ref for _, records in self.records for ref in records)


class RouteCatalog:
    """Registered pinned routes, generalized to an immutable multi-root snapshot.

    The reverse index covers arguments, maps and slots, without opening expert
    implementations. Retained metadata is snapshotted as canonical bytes. Public
    route maps are read-only. Live expert objects must obey version immutability.
    """

    _retained: _RetainedEvidence
    _metadata: MappingProxyType[int, tuple[Module, Manifest]]
    _dependencies: MappingProxyType[str, frozenset[int]]
    _by_anchor: Mapping[str, tuple[int, ...]]
    _graph_nodes: MappingProxyType[str, tuple[Plan, ...]]
    _graph_tapes: dict[str, tuple[int, float | None, PreparedGraph]]

    def __init__(
        self,
        routes: Sequence[ProtectedRoute],
        retained: Sequence[Attestation] | None,
        *,
        _previous: RouteCatalog | None = None,
    ) -> None:
        entries: dict[str, ProtectedRoute] = {}
        dependents: dict[int, set[str]] = {}
        dependencies: dict[str, frozenset[int]] = {}
        metadata: dict[int, tuple[Module, Manifest]] = {}
        graph_nodes: dict[str, tuple[Plan, ...]] = {}

        def remember(module: Module) -> None:
            key = id(module)
            if key in metadata:
                return
            declared = module.manifest
            previous = None if _previous is None else _previous._metadata.get(key)
            if previous is not None and declared != previous[1]:
                raise ValueError("active expert manifest changed in place")
            metadata[key] = (module, declared)

        for route in tuple(routes):
            if route.anchor in entries:
                raise ValueError("duplicate protected route anchor")
            if _previous is not None and _previous.routes.get(route.anchor) is route:
                # Exact unchanged roots reuse their earlier type/dependency checks.
                keys = _previous._dependencies[route.anchor]
                for key in keys:
                    remember(_previous._metadata[key][0])
                if route.anchor in _previous._graph_nodes:
                    graph_nodes[route.anchor] = _previous._graph_nodes[route.anchor]
            else:
                nodes = tuple(plan_postorder(route.plan))
                modules = {
                    id(node.module): node.module for node in nodes if isinstance(node, Apply)
                }
                for module in modules.values():
                    remember(module)
                goal = output_type(route.plan)
                Contract(route.available, goal)
                if infer(tuple(modules.values()), route.available, route.plan) != goal:
                    raise ValueError("protected route is not well typed")
                keys = frozenset(modules)
                if type(route.graph_replay) is GraphReplayBinding:
                    graph_nodes[route.anchor] = nodes
            entries[route.anchor] = route
            dependencies[route.anchor] = keys
            for key in keys:
                dependents.setdefault(key, set()).add(route.anchor)
        if retained is None:
            if _previous is None or entries.keys() != _previous.routes.keys():
                raise ValueError("inherited evidence requires the same previous anchor set")
            evidence = _previous._retained
            by_anchor = _previous._by_anchor
        else:
            encoded = tuple(canonical(attestation.data()) for attestation in tuple(retained))
            evidence = _RetainedEvidence(encoded)
            positions: dict[str, list[int]] = {}
            for index in range(len(encoded)):
                identity = evidence.read(index).claim.get("identity")
                if not isinstance(identity, str) or identity not in entries:
                    raise ValueError("retained evaluation does not name a registered anchor")
                positions.setdefault(identity, []).append(index)
            by_anchor = MappingProxyType(
                {anchor: tuple(indices) for anchor, indices in positions.items()}
            )
        self._routes = MappingProxyType(entries)
        self._dependents = {key: frozenset(anchors) for key, anchors in dependents.items()}
        self._retained = evidence
        self._by_anchor = by_anchor
        self._dependencies = MappingProxyType(dependencies)
        self._metadata = MappingProxyType(metadata)
        self._graph_nodes = MappingProxyType(graph_nodes)
        self._graph_tapes = {} if _previous is None else {
            anchor: tape for anchor, tape in _previous._graph_tapes.items()
            if entries.get(anchor) is _previous.routes[anchor]
        }

    def dependents(self, module: Module) -> frozenset[str]:
        """The anchors of protected routes whose explicit plans use ``module``."""
        return self._dependents.get(id(module), frozenset())

    @property
    def routes(self) -> Mapping[str, ProtectedRoute]:
        return self._routes

    @property
    def retained(self) -> tuple[Attestation, ...]:
        return tuple(self._retained.read(index) for index in range(len(self._retained.encoded)))

    @property
    def record_evidence(self) -> tuple[tuple[str, tuple[Ref, ...]], ...]:
        """Attested records in claim order, including repeated anchors."""
        return self._retained.records

    @property
    def protected_records(self) -> frozenset[Ref]:
        """All references named by this snapshot's retained evaluations."""
        return self._retained.references

    def replace(
        self,
        changes: Sequence[tuple[Module, Module]],
        memory: MemoryBackend,
        issuers: Issuers,
        *,
        max_cases: int,
        budget: int,
        cost_budget: float | None = None,
        max_losses: int = 0,
        sampler: SampledGate | None = None,
    ) -> GuardedUpdate:
        """Publish a replacement snapshot only after all affected routes replay.

        Each case executes current and proposed plans with separate per-run
        invocation/cost budgets and ledgers. Codecs, scoring and storage/index
        work are outside those invocation budgets. Correctness is checked against both
        original trusted outcomes and actual current outcomes, protecting newly
        acquired retained successes too. Case limits count distinct route/record
        pairs; this method performs two executions per pair. Exceptions publish
        nothing. Snapshot copying/index rebuilding can cost linear catalog work.
        """
        substitutions: dict[int, Module] = {}
        affected: set[str] = set()
        for old, new in tuple(changes):
            known = self._metadata.get(id(old))
            if known is not None and old.manifest != known[1]:
                raise ValueError("active expert manifest changed in place")
            old_version = getattr(old, "identity", None) or old.manifest.ref
            new_version = getattr(new, "identity", None) or new.manifest.ref
            if (
                id(old) in substitutions
                or old is new
                or old_version == new_version
                or old.manifest.contract != new.manifest.contract
            ):
                raise ValueError(
                    "replacement needs unique sources, matching contracts and new versions"
                )
            substitutions[id(old)] = new
            affected.update(self._dependents.get(id(old), ()))
        anchors = tuple(anchor for anchor in self.routes if anchor in affected)
        memo: dict[int, Plan] = {}
        proposed = {
            anchor: replace(
                self.routes[anchor], plan=_rewrite(self.routes[anchor].plan, substitutions, memo)
            )
            for anchor in anchors
        }
        return self._publish(
            proposed,
            memory,
            issuers,
            max_cases=max_cases,
            budget=budget,
            cost_budget=cost_budget,
            max_losses=max_losses,
            sampler=sampler,
        )

    def validate_versions(self) -> None:
        """Refuse metadata drift before activating or changing this snapshot."""
        for module, declared in self._metadata.values():
            if module.manifest != declared:
                raise ValueError("active expert manifest changed in place")

    def replan(
        self,
        plans: Mapping[str, Plan],
        memory: MemoryBackend,
        issuers: Issuers,
        *,
        max_cases: int,
        budget: int,
        cost_budget: float | None = None,
        max_losses: int = 0,
        sampler: SampledGate | None = None,
    ) -> GuardedUpdate:
        """Guard explicit root-plan changes without altering other expert versions.

        Available inputs, output type, codec and scorer stay attached to the root.
        Different internal wiring is allowed; opaque old objects are never edited.
        """
        proposed = {}
        for anchor, candidate in tuple(plans.items()):
            route = self.routes[anchor]
            if output_type(candidate) != output_type(route.plan):
                raise ValueError("candidate changes the protected route output type")
            if candidate is not route.plan:
                proposed[anchor] = replace(route, plan=candidate)
        return self._publish(
            proposed,
            memory,
            issuers,
            max_cases=max_cases,
            budget=budget,
            cost_budget=cost_budget,
            max_losses=max_losses,
            sampler=sampler,
        )

    def _publish(
        self,
        proposed: Mapping[str, ProtectedRoute],
        memory: MemoryBackend,
        issuers: Issuers,
        *,
        max_cases: int,
        budget: int,
        cost_budget: float | None,
        max_losses: int,
        sampler: SampledGate | None,
    ) -> GuardedUpdate:
        if isinstance(budget, bool) or not isinstance(budget, int) or budget < 0:
            raise ValueError("budget must be a nonnegative integer")
        if cost_budget is not None and (not math.isfinite(cost_budget) or cost_budget < 0):
            raise ValueError("cost_budget must be finite and nonnegative")
        self.validate_versions()
        anchors = tuple(anchor for anchor in self.routes if anchor in proposed)
        covered = ({anchor for anchor in anchors if sampler.knows(anchor)} if sampler is not None
                   else self._by_anchor.keys() & proposed.keys())
        if covered != set(proposed):
            raise ValueError("an affected route has no retained evaluation")
        if sampler is None and len(anchors) == 1 and isinstance(memory, IndexedRecords):
            anchor = anchors[0]
            route = proposed[anchor]
            binding = route.graph_replay
            if type(binding) is GraphReplayBinding and type(route.decode) is ReplayPayload:
                _replay_limits(max_cases, max_losses)
                evidence = self._retained.indexed_baseline(anchor, self._by_anchor[anchor], issuers, max_cases)
                nodes = tuple(plan_postorder(route.plan))
                modules = {id(node.module): node.module for node in nodes if isinstance(node, Apply)}
                current_tape = self._compile_replay(anchor, binding, budget, cost_budget)
                retained, incumbent, admitted = admit_indexed_candidate(
                    memory, route, evidence, current_tape, nodes, tuple(modules.values()),
                    binding, budget, cost_budget, max_losses)
                catalog = self
                if admitted is not None:
                    catalog = self._publish_indexed_route(route, nodes, modules, admitted, budget, cost_budget)
                return GuardedUpdate(self, catalog, anchors, ReplayGate((retained,)), ReplayGate((incumbent,)))
        candidate_catalog = (
            RouteCatalog(
                tuple(proposed.get(anchor, route) for anchor, route in self.routes.items()),
                None,
                _previous=self,
            )
            if anchors
            else self
        )
        baseline: dict[str, list[bool]] = {anchor: [] for anchor in anchors}

        def run(anchor: str, plan: Plan, record: MemoryRecord) -> bool:
            route = self.routes[anchor]
            messages, label = route.decode(record)
            messages = tuple(messages)
            if tuple(message.type_id for message in messages) != route.available:
                raise ValueError("decoded memory inputs do not match the protected route")
            output = execute(
                plan,
                messages,
                Workspace(),
                budget,
                route.resolver,
                cost_budget,
                ledger=RiskLedger(),
            ).payload
            correct = route.correct(output, label)
            if type(correct) is not bool:
                raise TypeError("route correctness must be boolean")
            return correct

        def score(anchor: str, record: MemoryRecord) -> bool:
            baseline[anchor].append(run(anchor, self.routes[anchor].plan, record))
            return run(anchor, candidate_catalog.routes[anchor].plan, record)

        if sampler is not None:
            if max_losses:
                raise ValueError("sampled admission requires zero losses")

            def loss(anchor: str, record: MemoryRecord, original: bool) -> bool:
                # Lost if the candidate fails where the original baseline or
                # the current route succeeds; the current route runs only when
                # the candidate fails and the original baseline did too.
                if run(anchor, candidate_catalog.routes[anchor].plan, record):
                    return False
                return original or run(anchor, self.routes[anchor].plan, record)

            decision = sampler.decide(anchors, loss)
            catalog = candidate_catalog if decision.accepted else self
            empty = ReplayGate(())
            return GuardedUpdate(self, catalog, anchors, empty, empty, decision)

        _replay_limits(max_cases, max_losses)
        positions = sorted(index for anchor in anchors for index in self._by_anchor[anchor])
        frozen = self._retained.baselines(positions, issuers, max_cases)
        graphs = {
            anchor: (self._compile_replay(anchor, binding, budget, cost_budget),
                     candidate_catalog._compile_replay(anchor, binding, budget, cost_budget))
            for anchor in frozen
            if (binding := self.routes[anchor].graph_replay) is not None
        }
        retained_results, current_results = [], []
        for anchor, evidence in frozen.items():
            prepared = graphs.get(anchor)
            if prepared is not None:
                route = self.routes[anchor]
                assert route.graph_replay is not None
                original, incumbent = score_graph_route(
                    memory, route, evidence, *prepared, max_losses, route.graph_replay)
            else:
                original = _score_route(memory, anchor, evidence, score, max_losses)
                paired = tuple(zip(baseline[anchor], original.outcomes, strict=True))
                losses = sum(old and not new for old, new in paired)
                wins = sum(not old and new for old, new in paired)
                incumbent = ReplayResult(anchor, original.records, original.outcomes, losses, wins,
                                         losses <= max_losses)
            retained_results.append(original)
            current_results.append(incumbent)
        retained, current = ReplayGate(tuple(retained_results)), ReplayGate(tuple(current_results))
        catalog = candidate_catalog if retained.accepted and current.accepted else self
        return GuardedUpdate(self, catalog, anchors, retained, current)

    def _publish_indexed_route(self, route: ProtectedRoute, nodes: tuple[Plan, ...], modules: dict[int, Module],
                               admitted: _AdmittedGraph, budget: int, cost_budget: float | None) -> RouteCatalog:
        """Install the exact checked plan and update only its dependency entries."""
        # Indexed reads can release the GIL. Check the declarations whose tapes ran
        # before making the new snapshot visible to the caller.
        self.validate_versions()
        anchor = route.anchor
        old_keys, new_keys = self._dependencies[anchor], frozenset(modules)
        metadata, dependents = self._metadata.copy(), self._dependents.copy()
        for key in old_keys - new_keys:
            remaining = dependents[key] - {anchor}
            if remaining:
                dependents[key] = remaining
            else:
                del dependents[key]
                del metadata[key]
        for (key, module), declared in zip(modules.items(), admitted.manifests, strict=True):
            known = self._metadata.get(key)
            if module.manifest != declared or (known is not None and known[1] != declared):
                raise ValueError("proposed expert manifest changed during replay")
            if key not in old_keys:
                dependents[key] = dependents.get(key, frozenset()) | {anchor}
                metadata[key] = module, declared

        routes, dependencies, graph_nodes = self._routes.copy(), self._dependencies.copy(), self._graph_nodes.copy()
        routes[anchor], dependencies[anchor], graph_nodes[anchor] = route, new_keys, nodes
        snapshot = object.__new__(RouteCatalog)
        snapshot._routes = MappingProxyType(routes)
        snapshot._dependents = dependents
        snapshot._dependencies = MappingProxyType(dependencies)
        snapshot._metadata = MappingProxyType(metadata)
        snapshot._graph_nodes = MappingProxyType(graph_nodes)
        snapshot._retained = self._retained
        snapshot._by_anchor = self._by_anchor
        snapshot._graph_tapes = self._graph_tapes | {anchor: (budget, cost_budget, admitted.tape)}
        return snapshot

    def _compile_replay(self, anchor: str, binding: GraphReplayBinding,
                        budget: int, cost_budget: float | None) -> PreparedGraph:
        known = self._graph_tapes.get(anchor)
        if known is not None and known[0] == budget and known[1] == cost_budget:
            return known[2]
        route = self.routes[anchor]
        modules = self._replay_modules(anchor)
        if type(binding) is GraphReplayBinding:
            graph = binding._compile_nodes(self._graph_nodes[anchor], modules, route.available, budget=budget,
                                           cost_budget=cost_budget)
        else:
            graph = binding.compile(route.plan, modules, route.available, budget=budget, cost_budget=cost_budget)
        self._graph_tapes[anchor] = budget, cost_budget, graph
        return graph

    def _replay_modules(self, anchor: str) -> tuple[Module, ...]:
        keys = self._dependencies[anchor]
        return tuple(module for key, (module, _) in self._metadata.items() if key in keys)
