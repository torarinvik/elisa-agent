"""Replaying and sampling retained cases through native versions of routes in Elisa (§43.4, §43.5, §43.7).

``NativeReplay`` keeps native routes, their retained cases and what is known of each current version's answers in
arrays that Elisa reads and updates in one call per proposal. A route is one native expert; each answer is judged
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

from nca import native
from nca.evidence import Issuers
from nca.memory import MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref
from nca.retention import baselines

_UNKNOWN, _WRONG, _RIGHT = 0, 1, 2


@dataclass(frozen=True)
class ReplayVerdict:
    """Whether a proposal was accepted, how many retained cases were replayed, and the expert and judge calls."""

    accepted: bool
    cases: int
    calls: int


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
        self._replay = module.replay
        self.capacity, self.max_cases, self.confidence = capacity, max_cases, confidence
        self._paths, self._library_ends = bytearray(), array("q")
        self._libraries: dict[bytes, int] = {}
        self._routes, self._candidates, self._tallies = array("q"), array("q"), array("q")
        self._owners, self._input_ends, self._label_ends = array("q"), array("q"), array("q")
        self._inputs, self._labels = bytearray(), bytearray()
        self._baseline, self._known, self._outcomes = bytearray(), bytearray(), bytearray()

    def __len__(self) -> int:
        return len(self._candidates)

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
        self._candidates.append(-1)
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

    def gate(self, candidates: Mapping[int, int], *, max_losses: int = 0, install: bool = False) -> ReplayVerdict:
        """Replay a proposal giving routes candidate versions, by library index; installed if accepted and asked."""
        if type(max_losses) is not int or max_losses < 0:
            raise ValueError("replay budgets must be nonnegative integers")
        self._proposed(candidates)
        try:
            verdict = self._replay(self._paths, self._library_ends, self._routes, self._candidates, self._owners,
                                   self._inputs, self._input_ends, self._labels, self._label_ends, self._baseline,
                                   dict(capacity=self.capacity, confidence=self.confidence, max_losses=max_losses,
                                        install=install),
                                   self._known, self._outcomes, self._tallies)
            if install and verdict["accepted"]:
                for route, version in candidates.items():
                    self._routes[2 * route] = version
        finally:
            for route in candidates:
                self._candidates[route] = -1
        return ReplayVerdict(**verdict)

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

    def _proposed(self, candidates: Mapping[int, int]) -> None:
        if not all(0 <= route < len(self) and self._is_library(version) for route, version in candidates.items()):
            raise IndexError("a candidate names no route or no library")
        for route, version in candidates.items():
            self._candidates[route] = version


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
        self._positions, self._losses = array("q", [0]), array("q")
        self._packed, self._ends = array("q"), array("q")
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

    def decide(self, candidates: Mapping[int, int]) -> SampledVerdict:
        """Admit a proposal giving routes candidate versions, by library index, only if fresh cases show no loss.

        A refusal for too few unused cases draws nothing and spends no budget. Otherwise the drawn cases are
        consumed, and the decision counted, even if answering them fails.
        """
        self._grow()
        if self._stale:
            self._packed = array("q", chain.from_iterable(self._pools))
            self._ends = array("q", accumulate(len(pool) for pool in self._pools))
            self._stale = False
        replay = self.replay
        replay._proposed(candidates)
        try:
            sampled = self._sample(replay._paths, replay._library_ends, replay._routes, replay._candidates,
                                   replay._inputs, replay._input_ends, replay._labels, replay._label_ends,
                                   replay._baseline, self._packed, self._ends, self._sampling, self._positions,
                                   self._losses, replay._outcomes)
        finally:
            for route in candidates:
                replay._candidates[route] = -1
        losses = tuple((route, self._losses[route]) for route in candidates)
        insufficient = tuple(route for route, lost in losses if lost < 0)
        index = sampled["index"]
        return SampledVerdict(None if index < 0 else index, sampled["cases"], () if index < 0 else losses,
                              insufficient, sampled["calls"])

    def _grow(self) -> None:
        """Give routes added to the replay since the last call empty pools."""
        added = len(self.replay) - len(self._pools)
        if added > 0:
            self._pools.extend([] for _ in range(added))
            self._positions = array("q", chain(self._positions[:-1], [0] * added, self._positions[-1:]))
            self._losses = array("q", bytes(8 * len(self._pools)))
            self._stale = True
