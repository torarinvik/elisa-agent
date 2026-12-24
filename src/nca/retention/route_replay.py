"""What a change of protected routes asks of Python: what is retained, the experts' numbers, and plans tried on records."""

from __future__ import annotations

import json
from collections import defaultdict
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from functools import cached_property
from types import MappingProxyType
from typing import TYPE_CHECKING

from nca.abi import Manifest, Module
from nca.evidence import EVALUATION, Issuers, trusted
from nca.evidence.attestations import _issuer_allowed
from nca.evidence.trust import Trust
from nca.memory import IndexedRecords, MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref, object_from
from nca.planner.terms import plan_postorder
from nca.retention import _MOST, _merge_baselines, _read_baseline
from nca.retention.graph import GraphReplayBinding, ReplayPayload, admit_indexed_candidate, modules_of, score_graph_route
from nca.runtime import BudgetExceeded, RiskLedger, execute
from nca.workspace import Workspace

if TYPE_CHECKING:
    from nca.episodes import PreparedGraph
    from nca.retention.routes import ProtectedRoute, RouteCatalog

_UNJUDGED = (BudgetExceeded, MemoryError, OSError, ImportError)
"""What says nothing about a plan that raises it: the run's budget ended, an effect was not granted, or memory, a file or a
library was not to be had."""


@dataclass(frozen=True)
class RouteEvidence:
    """A route's distinct retained records, a byte for each that is 1 where it was attested right, and who said so."""

    references: tuple[Ref, ...]
    bits: bytes
    issuers: tuple[str, ...]

    @cached_property
    def outcomes(self) -> tuple[bool, ...]:
        return tuple(map(bool, self.bits))


NO_EVIDENCE = RouteEvidence((), b"", ())


@dataclass(frozen=True)
class RetainedEvidence:
    """The retained evaluations as immutable bytes, which all snapshots of a catalog share."""

    encoded: tuple[bytes, ...]
    positions: Mapping[str, tuple[int, ...]]
    """The evaluations of each route."""
    _known: dict[str, RouteEvidence] = field(default_factory=dict, init=False, repr=False, compare=False)

    def read(self, index: int) -> Attestation:
        attestation = object_from(json.loads(self.encoded[index]))
        if not isinstance(attestation, Attestation) or attestation.kind != EVALUATION:
            raise ValueError("expected a retained evaluation")
        return attestation

    def of_route(self, anchor: str, issuers: Issuers) -> RouteEvidence:
        """What is retained of a route. Its records are checked once, and who attested them each time."""
        positions = self.positions.get(anchor, ())
        known = self._known.get(anchor)
        if known is None or isinstance(issuers, Trust):
            allowed = all(trusted(self.read(index), issuers) for index in positions)
        else:
            allowed = all(_issuer_allowed(issuer, issuers) for issuer in known.issuers)
        if not allowed:
            raise ValueError("replay requires trusted evaluation attestations")
        if known is None and positions:
            claims = [self.read(index) for index in positions]
            merged = _merge_baselines([_read_baseline(claim) for claim in claims], max_cases=_MOST)[anchor]
            known = self._known[anchor] = RouteEvidence(*merged, tuple(claim.issuer for claim in claims))
        return known or NO_EVIDENCE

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


class KnownExperts:
    """The numbers that the table of routes has for expert objects, and what each declared when it got its number."""

    def __init__(self, entries: Mapping[int, tuple[Module, Manifest]] = MappingProxyType({})) -> None:
        self.entries = dict(entries)
        self.numbers = {id(module): number for number, (module, _) in self.entries.items()}

    def number(self, module: Module) -> int:
        found = self.numbers.get(id(module))
        if found is None:
            found = self.numbers[id(module)] = max(self.entries, default=-1) + 1
            self.entries[found] = module, module.manifest
        return found

    def stands(self, number: int) -> bool:
        module, declared = self.entries[number]
        return module.manifest == declared

    def only(self, numbers: Iterable[int]) -> KnownExperts:
        return KnownExperts({number: self.entries[number] for number in numbers})


class RouteReplay:
    """What Elisa asks of Python while it judges a change. Routes are numbers, and a plan is the present or the proposed one."""

    def __init__(self, catalog: RouteCatalog, proposed: Mapping[int, ProtectedRoute], memory: MemoryBackend,
                 budget: int, cost_budget: float | None) -> None:
        self.catalog, self.proposed, self.memory = catalog, proposed, memory
        self.budget, self.cost_budget = budget, cost_budget
        self.evidence: dict[int, RouteEvidence] = {}
        self.ends: dict[int, int] = {}
        self.right, self.max_losses = memoryview(b""), 0
        self.graphs: dict[int, tuple[PreparedGraph, PreparedGraph]] | None = None
        self.tapes: dict[str, tuple[int, float | None, PreparedGraph]] = {}
        self.drawn: defaultdict[int, list[Ref]] = defaultdict(list)

    def expect(self, evidence: Sequence[RouteEvidence], ends: Sequence[int], max_losses: int) -> bytearray:
        """Take what is retained of each route, up to where ``ends`` says, and give the bytes that ``replay`` fills: for each
        route its present plan on all cases and then the proposed one."""
        self.evidence, self.ends = dict(zip(self.proposed, evidence, strict=True)), dict(zip(self.proposed, ends, strict=True))
        right = bytearray(2 * (ends[-1] if ends else 0))
        self.right, self.max_losses = memoryview(right), max_losses
        return right

    @cached_property
    def native_proposal(self) -> bool:
        """Whether the store's kernel checks, prepares and scores the only proposal in one call."""
        if len(self.proposed) != 1 or not isinstance(self.memory, IndexedRecords):
            return False
        route, = self.proposed.values()
        return type(route.graph_replay) is GraphReplayBinding and type(route.decode) is ReplayPayload

    def replay(self, number: int) -> bool:
        """Score a route whose plans have native graphs. Others are asked for case by case."""
        route, evidence, end = self.proposed[number], self.evidence[number], self.ends[number]
        binding, right = route.graph_replay, self.right[2 * (end - len(evidence.bits)):2 * end]
        if self.native_proposal:
            assert binding is not None and isinstance(self.memory, IndexedRecords)
            tape = admit_indexed_candidate(
                self.memory, route, evidence.references, evidence.bits, self._present_graph(route.anchor), binding,
                self.budget, self.cost_budget, self.max_losses, right)
            if tape is not None:
                self.tapes[route.anchor] = self.budget, self.cost_budget, tape
            return True
        if self.graphs is None:
            # Every proposal is prepared before any is replayed.
            self.graphs = {place: self._graphs(each) for place, each in self.proposed.items()
                           if each.graph_replay is not None}
        if binding is None:
            return False
        score_graph_route(self.memory, route, evidence.references, evidence.bits, *self.graphs[number], binding,
                          right)
        return True

    def _present_graph(self, anchor: str) -> PreparedGraph:
        return self.catalog._compile_replay(self.catalog.routes[anchor], self.budget, self.cost_budget)

    def _graphs(self, route: ProtectedRoute) -> tuple[PreparedGraph, PreparedGraph]:
        candidate = compiled(route, self.budget, self.cost_budget)
        self.tapes[route.anchor] = self.budget, self.cost_budget, candidate
        return self._present_graph(route.anchor), candidate

    def record(self, number: int, case: int) -> MemoryRecord:
        return self.memory.get(self.evidence[number].references[case])

    def tried(self, number: int, proposed: bool, record: MemoryRecord) -> bool:
        """Whether a plan is right on a record. One that fails by itself is wrong there."""
        candidate = self.proposed[number]
        route = self.catalog.routes[candidate.anchor]
        messages, label = route.decode(record)
        messages = tuple(messages)
        if tuple(message.type_id for message in messages) != route.available:
            raise ValueError("decoded memory inputs do not match the protected route")
        try:
            output = execute((candidate if proposed else route).plan, messages, Workspace(), self.budget, route.resolver,
                             self.cost_budget, ledger=RiskLedger()).payload
        except _UNJUDGED:
            raise
        except Exception:
            return False
        correct = route.correct(output, label)
        if type(correct) is not bool:
            raise TypeError("route correctness must be boolean")
        return correct

    def tried_drawn(self, number: int, proposed: bool, reference: Ref) -> bool:
        if proposed:
            self.drawn[number].append(reference)
        return self.tried(number, proposed, self.memory.get(reference))


def compiled(route: ProtectedRoute, budget: int, cost_budget: float | None) -> PreparedGraph:
    assert route.graph_replay is not None
    return route.graph_replay.compile(route.plan, modules_of(tuple(plan_postorder(route.plan))), route.available,
                                      budget=budget, cost_budget=cost_budget)
