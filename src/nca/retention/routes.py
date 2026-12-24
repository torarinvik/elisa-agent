"""Protected routes and changes of them that lose no retained case (§43.5).

``RouteCatalog`` is a handle on the table of routes that Elisa keeps (``native/retention/route_tables.elisa.inc``): which
route rests on which experts, what a change needs, how it does on the retained cases and whether it is made. Python has
the plans, experts and codecs, whose numbers the table holds, and runs a plan on a case when it is asked to.

Opaque experts and resolvers remain pinned objects. Only explicit plan wiring is
rewritten; changing a hidden implementation requires a new outer expert version.
Experts, codecs and resolvers must not mutate active implementations or perform
irreversible actions during replay. This is not a host-language sandbox.
"""

from __future__ import annotations

import math
from array import array
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from itertools import accumulate, chain
from types import MappingProxyType
from typing import TYPE_CHECKING, Any, NoReturn

from nca import native
from nca.abi import Contract, Message, Module, TypeId
from nca.evidence import Issuers
from nca.memory import MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref, canonical
from nca.planner import Apply, Map, Plan, output_type
from nca.planner.terms import plan_postorder
from nca.retention import _MOST, ReplayGate, ReplayResult, _replay_limits
from nca.retention.graph import GraphReplayBinding, ReplayPayload, exact_bytes, modules_of
from nca.retention.route_replay import KnownExperts, RetainedEvidence, RouteEvidence, RouteReplay, compiled
from nca.retention.sampled import SampledDecision, SampledGate, SampledRoute, packed
from nca.router import infer
from nca.runtime import Resolver
from nca.runtime.columns import columns_of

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
    """The plan with other versions of its experts. Elisa tells which nodes they reach, and those are made anew."""
    columns = columns_of(plan)
    changed = bytes(id(module) in changes for module in columns.modules)
    places = native.required("gating").changed_nodes(columns.nodes, columns.links, columns.root, changed)
    for node, first, count, taken in (
            (columns.plans[place], *columns.nodes[6 * place + 3:6 * place + 6]) for place in places):
        if id(node) in memo:
            continue
        below = [memo.get(id(child), child) for child in
                 (columns.plans[link] for link in columns.links[first:first + count + taken])]
        if isinstance(node, Map):
            memo[id(node)] = replace(node, source=below[0], body=below[1])
        elif isinstance(node, Apply):
            memo[id(node)] = replace(node, module=changes.get(id(node.module), node.module),
                                     args=tuple(below[:count]), slots=tuple(below[count:]))
    return memo.get(id(plan), plan)


@dataclass(frozen=True)
class GuardedUpdate:
    """What came of a change. ``affected`` and the results of both gates are in the order of the catalog's routes."""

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


def _offered(routes: Iterable[ProtectedRoute], experts: KnownExperts, checked: bool = False) -> dict[str, object]:
    """The plans of routes as Elisa takes them. Those that were ``checked`` are known to be well typed."""
    fits, asked, ends = bytearray(), array("q"), array("q")
    for route in routes:
        modules = modules_of(tuple(plan_postorder(route.plan)))
        fits.append(checked or _well_typed(route, modules))
        asked.extend(map(experts.number, modules))
        ends.append(len(asked))
    return dict(fits=fits, experts=asked, ends=ends)


def _well_typed(route: ProtectedRoute, modules: tuple[Module, ...]) -> bool:
    goal = output_type(route.plan)
    Contract(route.available, goal)
    return infer(modules, route.available, route.plan) == goal


class RouteCatalog:
    """Registered pinned routes and the retained evaluations that protect them, as an immutable snapshot.

    A change makes another snapshot, and this one stays as it is. Dependencies are the experts that a plan itself names,
    in arguments, maps and slots; implementations are not opened. Retained metadata is kept as canonical bytes. Public
    route maps are read-only. Live expert objects must obey version immutability.
    """

    _routes: Mapping[str, ProtectedRoute]
    _anchors: tuple[str, ...]
    """The names of the routes by their numbers."""
    _table: Any
    _experts: KnownExperts
    _retained: RetainedEvidence
    _graph_tapes: dict[str, tuple[int, float | None, PreparedGraph]]

    def __init__(self, routes: Sequence[ProtectedRoute], retained: Sequence[Attestation]) -> None:
        rows, experts = tuple(routes), KnownExperts()
        types = [(*route.available, output_type(route.plan)) for route in rows]
        kernel = native.required("retaining")
        try:
            table = kernel.open_routes(experts.stands, *packed(route.anchor for route in rows),
                                       *packed(chain.from_iterable(types)), array("q", accumulate(map(len, types))),
                                       _offered(rows, experts))
        except kernel.RouteTableError as error:
            _refuse(error, "duplicate protected route anchor")
        positions: dict[str, list[int]] = {}
        entries = {route.anchor: route for route in rows}
        encoded = tuple(canonical(attestation.data()) for attestation in retained)
        for index, attestation in enumerate(map(RetainedEvidence(encoded, {}).read, range(len(encoded)))):
            identity = attestation.claim.get("identity")
            if not isinstance(identity, str) or identity not in entries:
                raise ValueError("retained evaluation does not name a registered anchor")
            positions.setdefault(identity, []).append(index)
        self._hold(entries, table, experts, RetainedEvidence(
            encoded, {anchor: tuple(indices) for anchor, indices in positions.items()}), {})

    def _hold(self, routes: Mapping[str, ProtectedRoute], table: Any, experts: KnownExperts, retained: RetainedEvidence,
              tapes: dict[str, tuple[int, float | None, PreparedGraph]]) -> None:
        self._routes, self._anchors = MappingProxyType(dict(routes)), tuple(routes)
        self._table, self._experts, self._retained, self._graph_tapes = table, experts, retained, tapes

    def dependents(self, module: Module) -> frozenset[str]:
        """The anchors of protected routes whose explicit plans use ``module``."""
        return frozenset(map(self._anchors.__getitem__, self._asking([module])))

    def _asking(self, modules: Iterable[Module]) -> array[int]:
        known = array("q", (number for module in modules
                            if (number := self._experts.numbers.get(id(module))) is not None))
        return array("q", native.required("retaining").routes_asking(self._table, known))

    def bound(self, anchors: Iterable[str]) -> Any:
        """What finds each of these routes by the types it takes and gives, for ``answering``."""
        kernel, wanted = native.required("retaining"), frozenset(anchors)
        try:
            return kernel.bind_routes(self._table, array("q", (
                number for number, anchor in enumerate(self._anchors) if anchor in wanted)))
        except kernel.RouteTableError as error:
            _refuse(error)

    def answering(self, signatures: Any, available: Sequence[TypeId], goal: TypeId) -> str | None:
        """The route among those ``bound`` that takes and gives these types, in this snapshot or a later one."""
        number = native.required("retaining").bound_route(signatures, *packed((*available, goal)))
        return None if number < 0 else self._anchors[number]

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
        pairs; this method performs two executions per pair.

        A plan that fails by itself on a case, by an expert's exception or a request that nobody
        resolves, is wrong there. What says nothing about the plan stops the change and is raised:
        a budget that ended, an effect that was not granted, too little memory, or a file or library
        that is missing. So does whatever a codec raises. Exceptions publish nothing.
        """
        substitutions: dict[int, Module] = {}
        changes = tuple(changes)
        for old, new in changes:
            number = self._experts.numbers.get(id(old))
            if number is not None and not self._experts.stands(number):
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
        memo: dict[int, Plan] = {}
        proposed = {
            number: replace(route, plan=_rewrite(route.plan, substitutions, memo))
            for number in self._asking(old for old, _ in changes)
            for route in (self.routes[self._anchors[number]],)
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
        kernel = native.required("retaining")
        try:
            kernel.check_experts(self._table, self._experts.stands)
        except kernel.RouteTableError as error:
            _refuse(error)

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
        given = dict(plans)
        for anchor, candidate in given.items():
            if output_type(candidate) != output_type(self.routes[anchor].plan):
                raise ValueError("candidate changes the protected route output type")
        proposed = {number: replace(self.routes[anchor], plan=given[anchor]) for number, anchor in enumerate(self._anchors)
                    if anchor in given and given[anchor] is not self.routes[anchor].plan}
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
        proposed: Mapping[int, ProtectedRoute],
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
        if sampler is not None and max_losses:
            raise ValueError("sampled admission requires zero losses")
        _replay_limits(max_cases, max_losses)
        self.validate_versions()
        kernel, experts = native.required("retaining"), KnownExperts(self._experts.entries)
        replay = RouteReplay(self, proposed, memory, budget, cost_budget)
        table, numbers = kernel.copy_routes(self._table), array("q", proposed)
        plans = _offered(proposed.values(), experts, sampler is None and replay.native_proposal)
        anchors = tuple(route.anchor for route in proposed.values())
        try:
            if sampler is not None:
                found = kernel.sample_routes(table, sampler._kept, replay.tried_drawn, experts.stands, numbers, plans)
                decision = _decision(found, anchors, replay.drawn)
                accepted, gates = decision.accepted, (ReplayGate(()), ReplayGate(()), decision)
            else:
                evidence = [self._retained.of_route(anchor, issuers) for anchor in anchors]
                ends = array("q", accumulate(len(each.bits) for each in evidence))
                right = bytearray(2 * (ends[-1] if ends else 0))
                replay.evidence, replay.max_losses = dict(zip(numbers, evidence)), max_losses
                replay.right = {number: memoryview(right)[2 * (end - len(each.bits)):2 * end]
                                for number, each, end in zip(numbers, evidence, ends, strict=True)}
                found = kernel.change_routes(
                    table, (replay.replay, replay.record, replay.tried), experts.stands, numbers, plans,
                    dict(once=b"".join(each.bits for each in evidence), ends=ends, right=right),
                    min(max_cases, _MOST), min(max_losses, _MOST))
                accepted, gates = found["accepted"], (*_gates(found, anchors, evidence, ends, max_losses), None)
        except kernel.RouteTableError as error:
            _refuse(error, active=self._experts)
        catalog = self
        if accepted and anchors:
            tapes = {anchor: tape for anchor, tape in self._graph_tapes.items() if anchor not in anchors}
            catalog = object.__new__(RouteCatalog)
            catalog._hold(self._routes | {route.anchor: route for route in proposed.values()}, table,
                          experts.only(kernel.route_experts(table)), self._retained, tapes | replay.tapes)
        return GuardedUpdate(self, catalog, anchors, *gates)

    def _compile_replay(self, route: ProtectedRoute, budget: int, cost_budget: float | None) -> PreparedGraph:
        known = self._graph_tapes.get(route.anchor)
        if known is not None and known[0] == budget and known[1] == cost_budget:
            return known[2]
        graph = compiled(route, budget, cost_budget)
        self._graph_tapes[route.anchor] = budget, cost_budget, graph
        return graph


def _gates(found: Mapping[str, Any], anchors: tuple[str, ...], evidence: Sequence[RouteEvidence], ends: array[int],
           max_losses: int) -> tuple[ReplayGate, ReplayGate]:
    """How the proposed plans did against what was attested and against the present plans."""
    outcomes = []
    for each, end in zip(evidence, ends, strict=True):
        right = bytes(found["right"][end - len(each.bits):end])
        outcomes.append(each.outcomes if right == each.bits else tuple(map(bool, right)))

    def gate(kind: str) -> ReplayGate:
        return ReplayGate(tuple(
            ReplayResult(anchor, each.references, right, losses, wins, losses <= max_losses)
            for anchor, each, right, losses, wins in zip(
                anchors, evidence, outcomes, found[f"{kind}_losses"], found[f"{kind}_wins"], strict=True)))

    return gate("retained"), gate("present")


def _decision(found: Mapping[str, Any], anchors: tuple[str, ...], drawn: Mapping[int, list[Ref]]) -> SampledDecision:
    if found["decision"] < 0:
        return SampledDecision(None, found["cases"], (), tuple(
            anchor for anchor, losses in zip(anchors, found["losses"], strict=True) if losses < 0))
    return SampledDecision(found["decision"], found["cases"], tuple(
        SampledRoute(anchor, tuple(records), losses)
        for anchor, records, losses in zip(anchors, drawn.values(), found["losses"], strict=True)))


def _refuse(error: Any, named: str = "there is no such route", active: KnownExperts | None = None) -> NoReturn:
    """Raise for Python what the table of routes refused."""
    match error.variant:
        case "Types":
            raise ValueError("protected route is not well typed") from None
        case "Unproven":
            raise ValueError("an affected route has no retained evaluation") from None
        case "Limits":
            raise ValueError("retained replay exceeds case budget") from None
        case "Changed" if active is None or error.payload["expert"] in active.entries:
            raise ValueError("active expert manifest changed in place") from None
        case "Changed":
            raise ValueError("proposed expert manifest changed during replay") from None
        case "Gate":
            raise ValueError("no number of cases is known to show so small a loss rate") from None
        case "Ambiguous":
            raise ValueError("ambiguous protected signature needs explicit bindings") from None
        case "Route":
            raise ValueError(named) from None
    raise error
