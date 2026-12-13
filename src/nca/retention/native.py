"""Replaying and sampling retained cases through native versions of routes in Elisa (§43.4, §43.5, §43.7).

``NativeReplay`` keeps native routes, their retained cases and what is known of each current version's answers in
arrays that Elisa reads and updates in one call for a whole batch of proposals, the libraries opened once for it. A route is one native expert; each answer is judged
against its case's label by the route's native judge (``nca_judge_v1``) or, without one, by equal bytes. ``gate``
replays the cases of the routes a proposal changes through both versions and accepts it as ``replay_gate`` and
``RouteCatalog.replace`` together would: no changed route may lose more than ``max_losses`` of the cases its retained
baseline got right, nor of those its current version gets right. Versions and judges must answer a case alike
whenever asked, which is what lets the current versions' answers be kept between proposals.

``NativeSampledGate`` decides proposals over the same cases by sampled admission instead (``SampledGate``): each
decision reads only the fresh cases it draws, however many are retained.
"""
from __future__ import annotations

import math
import random
from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from itertools import accumulate, chain
from pathlib import Path
from typing import NamedTuple

from nca import native
from nca.evidence import Issuers
from nca.memory import MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref
from nca.retention import baselines

_UNKNOWN, _WRONG, _RIGHT = 0, 1, 2
# A replayed proposal's acceptance, cases and calls; each route's losses and wins against its baseline, then its
# current version.
_REPLAY_COLUMNS, _TALLY_COLUMNS = 3, 4
# A sampled decision's index, cases, acceptance and calls.
_VERDICT_COLUMNS = 4


class ReplayVerdict(NamedTuple):
    """Whether a proposal was accepted, how many retained cases were replayed, and the expert and judge calls."""

    accepted: bool
    cases: int
    calls: int


class Recorded(NamedTuple):
    """What routes' current versions answered on chosen retained cases: the cases, and their answers packed in
    order, ``ends[position]`` the end of the answer to ``cases[position]``. An unanswered case has no bytes, and
    ``answers`` keeps unused room behind the last answer."""

    cases: array[int]
    answers: bytearray
    ends: array[int]
    answered: int

    def answer(self, position: int) -> bytes:
        """The answer to the case at a position, empty if it had none."""
        return bytes(self.answers[self.ends[position - 1] if position else 0:self.ends[position]])


class NativeConsolidation(NamedTuple):
    """A consolidation's verdict, the candidate's library, the examples its fitter was given and the libraries
    left without a route to serve."""

    verdict: ReplayVerdict | SampledVerdict
    candidate: int
    examples: int
    retired: tuple[int, ...]

    @property
    def accepted(self) -> bool:
        return self.verdict.accepted


class NativeReplay:
    """Retained cases of native routes, replayed in Elisa for each proposal.

    ``capacity`` bounds an answer's bytes and ``confidence`` is the least chance an answer needs to stand as its
    route's output. At most ``max_cases`` cases are retained.
    """

    def __init__(self, *, capacity: int, max_cases: int, confidence: float = 0.0) -> None:
        if type(capacity) is not int or capacity <= 0 or type(max_cases) is not int or max_cases < 0:
            raise ValueError("an answer's capacity is positive and the retained cases are bounded")
        if not (math.isfinite(confidence) and 0.0 <= confidence <= 1.0):
            raise ValueError("the confidence asked for is a chance")
        module = native.load("episodes")
        if module is None or not hasattr(module, "replay"):
            raise RuntimeError("native replay requires a compiled episodes extension with replay")
        self._replay, self._record = module.replay, getattr(module, "record_answers", None)
        self._select = getattr(module, "consolidate_selected", None)
        self.capacity, self.max_cases, self.confidence = capacity, max_cases, confidence
        self._paths, self._library_ends = bytearray(), array("q")
        self._recorded: Recorded | None = None
        self._row, self._verdict = array("q"), array("q", bytes(8 * _REPLAY_COLUMNS))
        self._replaying: dict[tuple[int, bool], dict[str, int | float | bool]] = {}
        self._libraries: dict[bytes, int] = {}
        self._routes, self._tallies = array("q"), array("q")
        self._owners, self._input_ends, self._label_ends = array("q"), array("q"), array("q")
        self._inputs, self._labels = bytearray(), bytearray()
        self._baseline, self._known, self._outcomes = bytearray(), bytearray(), bytearray()
        self._retained = dict(inputs=self._inputs, input_ends=self._input_ends, labels=self._labels,
                              label_ends=self._label_ends, baseline=self._baseline)

    def __len__(self) -> int:
        return len(self._routes) // 2

    @property
    def cases(self) -> int:
        """How many cases are retained."""
        return len(self._owners)

    def library(self, path: Path) -> int:
        """The index of a native library, registered once; versions and judges name libraries by it."""
        encoded = native.library_path(path)
        if encoded not in self._libraries:
            self._paths += encoded
            self._library_ends.append(len(self._paths))
            self._libraries[encoded] = len(self._libraries)
        return self._libraries[encoded]

    def route(self, current: int, *, judge: int | None = None) -> int:
        """Add a route whose current version is a registered library, judged by another or by equal bytes."""
        if not self._is_library(current) or (judge is not None and not self._is_library(judge)):
            raise IndexError("no library has this index")
        self._routes.extend((current, -1 if judge is None else judge))
        self._tallies.extend((0, 0, 0, 0))
        return len(self) - 1

    def retain(self, route: int, input: bytes, label: bytes, *, passed: bool) -> int:
        """Retain a case of a route with whether its trusted baseline was right, and return its index."""
        if not 0 <= route < len(self):
            raise IndexError("no route has this index")
        if not input or not label:
            raise ValueError("a retained case has an input and a label")
        if self.cases >= self.max_cases:
            raise ValueError("retained replay exceeds case budget")
        self._owners.append(route)
        self._inputs += input
        self._input_ends.append(len(self._inputs))
        self._labels += label
        self._label_ends.append(len(self._labels))
        self._baseline.append(1 if passed else 0)
        self._known.append(_UNKNOWN)
        self._outcomes.append(0)
        return self.cases - 1

    def retain_attested(self, memory: MemoryBackend, retained: Sequence[Attestation], issuers: Issuers,
                        routes: Mapping[str, int], case: Callable[[MemoryRecord], tuple[bytes, bytes]]) -> None:
        """Retain the cases of trusted evaluation attestations, validated as ``replay_gate`` does: ``routes`` names
        the route of each attested identity and ``case`` reads a record's input and label."""
        for identity, baseline in baselines(retained, issuers, max_cases=self.max_cases - self.cases).items():
            for reference, bit in baseline.items():
                input, label = case(memory.get(reference))
                self.retain(routes[identity], input, label, passed=bit == "1")

    def encode(self, proposals: Sequence[Mapping[int, int]]) -> array[int]:
        """Proposals as ``replay_encoded`` reads them: a row for each, each route's candidate library or -1. A row
        stays valid until another route is added."""
        width = len(self)
        rows = array("q", [-1]) * (width * len(proposals))
        for row, candidates in enumerate(proposals):
            if not all(type(route) is int and 0 <= route < width and self._is_library(version)
                       for route, version in candidates.items()):
                raise IndexError("a candidate names no route or no library")
            for route, version in candidates.items():
                rows[row * width + route] = version
        return rows

    def gate(self, candidates: Mapping[int, int], *, max_losses: int = 0, install: bool = False) -> ReplayVerdict:
        """Replay a proposal giving routes candidate versions, by library index; installed if accepted and asked."""
        row = self._proposal_row()
        try:
            for route, version in candidates.items():
                if type(route) is not int or not 0 <= route < len(row) or not self._is_library(version):
                    raise IndexError("a candidate names no route or no library")
                row[route] = version
            self.replay_encoded(row, self._verdict, self._tallies, max_losses=max_losses, install=install)
        finally:
            for route in candidates:
                if type(route) is int and 0 <= route < len(row):
                    row[route] = -1
        verdict = self._verdict
        return ReplayVerdict(verdict[0] == 1, verdict[1], verdict[2])

    def _proposal_row(self) -> array[int]:
        """The reusable one-proposal row, every route without a candidate, and tallies sized to the routes."""
        width = len(self._routes) // 2
        if len(self._row) != width:
            self._row = array("q", [-1]) * width
        if len(self._tallies) != _TALLY_COLUMNS * width:
            self._tallies = array("q", bytes(8 * _TALLY_COLUMNS * width))
        return self._row

    def _gate_route(self, route: int, candidate: int, max_losses: int) -> ReplayVerdict:
        """`gate` for one route's checked candidate, installed if accepted: a consolidation's every step."""
        row, verdict = self._proposal_row(), self._verdict
        row[route] = candidate
        try:
            self._replay(self._paths, self._library_ends, self._routes, row, self._owners, self._retained,
                         self._settings(max_losses, True), self._known, self._outcomes, self._tallies, verdict)
        finally:
            row[route] = -1
        return ReplayVerdict(verdict[0] == 1, verdict[1], verdict[2])

    def replay_encoded(self, candidates: array[int], verdicts: array[int], tallies: array[int], *,
                       max_losses: int = 0, install: bool = False) -> int:
        """Replay encoded proposals in order in one crossing, the libraries opened once for all of them, and return
        the cases replayed.

        Each proposal writes a row of ``verdicts``: 1 if it was accepted, else 0; its cases; and its expert and
        judge calls. It writes a row of ``tallies`` too, each route's losses and wins against its retained
        baseline, then against its current version. With ``install`` an accepted proposal's candidates become the
        current versions before the next proposal is replayed. A proposal changes what is known, and what is
        installed, only if its whole replay succeeds; a failure leaves the proposals before it in place.
        """
        batch = self._replay(self._paths, self._library_ends, self._routes, candidates, self._owners, self._retained,
                             self._settings(max_losses, install), self._known, self._outcomes, tallies, verdicts)
        return batch["cases"]

    def _settings(self, max_losses: int, install: bool) -> dict[str, int | float | bool]:
        """How a replay is asked and gated, as the kernel reads it."""
        replaying = self._replaying.get((max_losses, install))
        if replaying is None:
            if type(max_losses) is not int or max_losses < 0:
                raise ValueError("replay budgets must be nonnegative integers")
            replaying = self._replaying[max_losses, install] = dict(
                capacity=self.capacity, confidence=self.confidence, max_losses=max_losses, install=bool(install))
        return replaying

    def record(self, cases: Sequence[int], *, room: int | None = None, route: int | None = None,
               into: Recorded | None = None) -> Recorded:
        """Ask each chosen case of its route's current version, in one crossing, and keep the answers (§43.10).

        ``room`` bounds the answers' bytes; it must leave a whole answer's capacity before every case, which the
        default, a capacity for each case, always does. With ``route``, every case must be that route's. ``into``
        gives an earlier recording of as many cases whose buffers this one overwrites instead of making new ones.
        """
        chosen = cases if isinstance(cases, array) and cases.typecode == "q" else array("q", cases)
        room = self.capacity * len(chosen) if room is None else room
        if type(room) is not int or room < 0:
            raise ValueError("the room for answers is a nonnegative number of bytes")
        return self._recording(chosen, room, -1 if route is None else route, into)

    def _recording(self, chosen: array[int], room: int, route: int, into: Recorded | None) -> Recorded:
        """`record` once its cases are packed and its room checked, reusing ``into``'s buffers where they fit."""
        if self._record is None:
            raise RuntimeError("recording answers requires a compiled episodes extension with record_answers")
        if into is not None and len(into.answers) == room and len(into.ends) == len(chosen):
            answers, ends = into.answers, into.ends
        else:
            answers, ends = bytearray(room), array("q", bytes(8 * len(chosen)))
        recording = self._record(self._paths, self._library_ends, self._routes, self._owners, self._retained,
                                 chosen, route, self.capacity, self.confidence, answers, ends)
        return Recorded(chosen, answers, ends, recording["answered"])

    def install(self, route: int, version: int) -> int:
        """Make a registered library a route's current version, forgetting what was known of the old one's
        answers, and return the library it replaces."""
        if not 0 <= route < len(self) or not self._is_library(version):
            raise IndexError("no route or no library has this index")
        replaced = self._routes[2 * route]
        self._routes[2 * route] = version
        for case, owner in enumerate(self._owners):
            if owner == route:
                self._known[case] = _UNKNOWN
        return replaced

    def consolidate(self, route: int, distill: Callable[[Recorded], Path | int], cases: Sequence[int], *,
                    max_losses: int = 0, sampler: NativeSampledGate | None = None) -> NativeConsolidation:
        """Fit a compact version to a route's own recorded behaviour and install it only if the gate admits it.

        ``distill`` is given what the current version answers on ``cases`` and returns the candidate's library,
        by path or by the index it is registered under; it sees no label, and the recording it is given is
        overwritten by this route's next consolidation. Without ``sampler`` every retained case of the route is replayed; with one, the
        decision draws fresh cases, and ``cases`` must already have been drawn (Theorem 43.1). Elisa refuses
        cases that are not the route's.
        """
        if type(route) is not int or not 0 <= route < len(self._routes) // 2:
            raise IndexError("no route has this index")
        chosen = cases if type(cases) is array and cases.typecode == "q" else array("q", cases)
        if sampler is not None and not sampler.unused(route).isdisjoint(chosen):
            raise ValueError("consolidation must not train on cases the gate has not drawn")
        recorded = self._recorded = self._recording(chosen, self.capacity * len(chosen), route, self._recorded)
        fitted, replaced = distill(recorded), self._routes[2 * route]
        candidate = self.library(fitted) if isinstance(fitted, Path) else fitted
        if not self._is_library(candidate):
            raise IndexError("the fitter named no registered library")
        verdict: ReplayVerdict | SampledVerdict
        if sampler is None:
            verdict = self._gate_route(route, candidate, max_losses)
        else:
            verdict = sampler.decide({route: candidate})
            if verdict.accepted:
                self.install(route, candidate)
        # A library still serves if any route names it as its version or its judge.
        retired = (replaced,) if verdict.accepted and replaced not in self._routes else ()
        return NativeConsolidation(verdict, candidate, len(chosen), retired)

    def consolidate_selected(self, route: int, options: Sequence[int], cases: Sequence[int], *,
                             max_losses: int = 0) -> NativeConsolidation | None:
        """Consolidate a route by selection, in one Elisa call (§43.10).

        The current version's answers on ``cases`` are recorded, the first of the registered libraries
        ``options`` that reproduces every one of them, abstentions included, becomes the candidate, and it is
        installed only if the replay gate admits it. ``None`` where no option reproduces the recording.
        """
        if self._select is None:
            raise RuntimeError("selection requires a compiled episodes extension with consolidate_selected")
        chosen = cases if isinstance(cases, array) and cases.typecode == "q" else array("q", cases)
        offered = options if isinstance(options, array) and options.typecode == "q" else array("q", options)
        width, room, into = len(self), self.capacity * len(chosen), self._recorded
        if into is None or len(into.answers) != room or len(into.ends) != len(chosen):
            into = Recorded(chosen, bytearray(room), array("q", bytes(8 * len(chosen))), 0)
        self._recorded = into
        if len(self._tallies) != _TALLY_COLUMNS * width:
            self._tallies = array("q", bytes(8 * _TALLY_COLUMNS * width))
        verdict, replaced = self._verdict, self._routes[2 * route] if 0 <= route < width else -1
        candidate = self._select(self._paths, self._library_ends, self._routes, self._owners, self._retained,
                                 self._settings(max_losses, True), self._known, self._outcomes, self._tallies,
                                 verdict, route, offered, chosen, into.answers, into.ends)
        if candidate < 0:
            return None
        accepted = verdict[0] == 1
        retired = (replaced,) if accepted and replaced not in self._routes else ()
        return NativeConsolidation(ReplayVerdict(accepted, verdict[1], verdict[2]), candidate, len(chosen), retired)

    def tally(self, route: int) -> tuple[int, int, int, int]:
        """A route's losses and wins against its retained baseline, then against its current version, in the last
        proposal that changed it."""
        return tuple(self._tallies[4 * route:4 * route + 4])

    def outcome(self, case: int) -> bool:
        """Whether the last candidate to replay a case answered it rightly."""
        return self._outcomes[case] == 1

    def known(self, case: int) -> bool | None:
        """Whether the current version of a case's route answers it rightly, if that is known yet."""
        return None if self._known[case] == _UNKNOWN else self._known[case] == _RIGHT

    def owner(self, case: int) -> int:
        """The route a retained case belongs to."""
        return self._owners[case]

    def current(self, route: int) -> int:
        """The library of a route's current version."""
        return self._routes[2 * route]

    def _is_library(self, index: int) -> bool:
        return type(index) is int and 0 <= index < len(self._libraries)


@dataclass(frozen=True)
class SampledVerdict:
    """A sampled decision: its place in the risk budget, or ``None`` if it drew nothing; the cases drawn from each
    changed route; each such route's losses; the routes too short to draw from; and the expert and judge calls."""

    index: int | None
    cases: int
    losses: tuple[tuple[int, int], ...]
    insufficient: tuple[int, ...]
    calls: int

    @property
    def accepted(self) -> bool:
        return not self.insufficient and all(lost == 0 for _, lost in self.losses)


class NativeSampledGate:
    """Sampled admission over the retained cases of a ``NativeReplay`` (§43.7, Theorem 43.1), decided in Elisa.

    Each route's pool holds its cases in draw order: every batch ``add`` gives a route is shuffled with ``seed`` and
    placed behind its unused cases. A decision draws as many unused cases from every route a proposal changes as the
    decision's share of ``confidence`` needs, consumes them before they are answered, and accepts only if the
    candidates answer rightly every drawn case the retained baseline got right. If each pool is an i.i.d. sample of
    its route's operating distribution, the chance that any decision ever admits a candidate whose loss rate on a
    changed route exceeds ``tolerance`` is at most ``confidence`` (``NCA.sampledGate_sound``).
    """

    def __init__(self, replay: NativeReplay, *, tolerance: float, confidence: float, seed: int) -> None:
        if not (0 < tolerance < 1 and 0 < confidence < 1):
            raise ValueError("tolerance and confidence must lie in (0, 1)")
        module = native.load("episodes")
        if module is None or not hasattr(module, "sample"):
            raise RuntimeError("native sampled admission requires a compiled episodes extension with sample")
        self._sample = module.sample
        self.replay, self.tolerance, self.confidence = replay, tolerance, confidence
        self._sampling = dict(capacity=replay.capacity, confidence=replay.confidence, tolerance=tolerance,
                              risk=confidence)
        self._random = random.Random(seed)
        self._pools: list[list[int]] = []
        self._known: set[int] = set()
        self._attested: dict[tuple[str, Ref], str] = {}
        self._records: dict[int, Ref] = {}
        self._positions = array("q", [0])
        self._pool_record: dict[str, array[int]] = {}
        self._stale = False

    @property
    def decisions(self) -> int:
        """How many decisions have drawn cases."""
        return self._positions[-1]

    def add(self, route: int, cases: Sequence[int]) -> None:
        """Shuffle retained cases of a route and place them behind its unused cases."""
        self._grow()
        if not 0 <= route < len(self.replay):
            raise IndexError("no route has this index")
        if not all(type(case) is int and 0 <= case < self.replay.cases and self.replay.owner(case) == route
                   for case in cases):
            raise ValueError("a pooled case is a retained case of its route")
        fresh = list(cases)
        self._random.shuffle(fresh)
        self._pools[route].extend(fresh)
        self._known.add(route)
        self._stale = True

    def add_attested(self, memory: MemoryBackend, retained: Sequence[Attestation], issuers: Issuers,
                     routes: Mapping[str, int], case: Callable[[MemoryRecord], tuple[bytes, bytes]]) -> None:
        """Retain the unseen cases of trusted evaluation attestations and add them, as ``SampledGate.add`` does:
        ``routes`` names the route of each attested identity and ``case`` reads a record's input and label."""
        for identity, baseline in baselines(retained, issuers,
                                            max_cases=self.replay.max_cases - self.replay.cases).items():
            fresh = []
            for reference, bit in baseline.items():
                known = self._attested.get((identity, reference))
                if known is None:
                    input, label = case(memory.get(reference))
                    fresh.append(self.replay.retain(routes[identity], input, label, passed=bit == "1"))
                    self._attested[identity, reference] = bit
                    self._records[fresh[-1]] = reference
                elif known != bit:
                    raise ValueError("trusted retained outcomes disagree")
            self.add(routes[identity], fresh)

    def record(self, case: int) -> Ref | None:
        """The attested record a case was retained from, if ``add_attested`` retained it."""
        return self._records.get(case)

    def knows(self, route: int) -> bool:
        """Whether cases were ever added for a route."""
        return route in self._known

    def drawn(self, route: int) -> tuple[int, ...]:
        """A route's cases already drawn, in draw order; no decision will draw them again."""
        self._grow()
        return tuple(self._pools[route][:self._positions[route]])

    def unused(self, route: int) -> frozenset[int]:
        """A route's cases no decision has drawn yet; proposals must not be trained on them."""
        self._grow()
        return frozenset(self._pools[route][self._positions[route]:])

    def remaining(self, route: int) -> int:
        self._grow()
        return len(self._pools[route]) - self._positions[route]

    def encode(self, proposals: Sequence[Mapping[int, int]]) -> array[int]:
        """Proposals as ``decide_encoded`` reads them: a row for each, each route's candidate library or -1. A row
        stays valid until another route is added to the replay."""
        self._grow()
        return self.replay.encode(proposals)

    def decide(self, candidates: Mapping[int, int]) -> SampledVerdict:
        """Admit a proposal giving routes candidate versions, by library index, only if fresh cases show no loss.

        A refusal for too few unused cases draws nothing and spends no budget. Otherwise the drawn cases are
        consumed, and the decision counted, even if answering them fails.
        """
        row = self.encode([candidates])
        verdicts, losses = array("q", bytes(8 * _VERDICT_COLUMNS)), array("q", bytes(8 * len(row)))
        self.decide_encoded(row, verdicts, losses)
        index, cases, _, calls = verdicts
        lost = tuple((route, losses[route]) for route in candidates)
        return SampledVerdict(None if index < 0 else index, cases, () if index < 0 else lost,
                              tuple(route for route, count in lost if count < 0), calls)

    def decide_encoded(self, candidates: array[int], verdicts: array[int], losses: array[int], *,
                       commit: bool = True) -> int:
        """Decide encoded proposals in order in one crossing, the libraries opened once for all of them, and return
        the cases drawn.

        Each decision writes a row of ``verdicts``: its index, or -1 if it drew nothing; its cases; 1 if it was
        accepted, else 0; and its expert and judge calls. It writes a row of ``losses`` too, each changed route's
        losses, or -1 where its pool was short. Without ``commit`` the decisions are a trial: each sees the draws of
        those before it, and afterwards every case is unused and every decision uncounted again, so their verdicts
        admit nothing.
        """
        self._grow()
        if self._stale:
            self._pool_record = dict(cases=array("q", chain.from_iterable(self._pools)),
                                     ends=array("q", accumulate(len(pool) for pool in self._pools)))
            self._stale = False
        replay = self.replay
        batch = self._sample(replay._paths, replay._library_ends, replay._routes, candidates, replay._retained,
                             self._pool_record, self._sampling,
                             self._positions if commit else array("q", self._positions), losses, replay._outcomes,
                             verdicts)
        return batch["cases"]

    def _grow(self) -> None:
        """Give routes added to the replay since the last call empty pools."""
        added = len(self.replay) - len(self._pools)
        if added > 0:
            self._pools.extend([] for _ in range(added))
            self._positions = array("q", chain(self._positions[:-1], [0] * added, self._positions[-1:]))
            self._stale = True
