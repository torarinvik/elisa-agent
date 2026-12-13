"""Replaying retained cases through native versions of routes in Elisa (§43.4, §43.5).

``NativeReplay`` keeps native routes, their retained cases and what is known of each current version's answers in
arrays that Elisa reads and updates in one call per proposal. A route is one native expert; each answer is judged
against its case's label by the route's native judge (``nca_judge_v1``) or, without one, by equal bytes. ``gate``
replays the cases of the routes a proposal changes through both versions and accepts it as ``replay_gate`` and
``RouteCatalog.replace`` together would: no changed route may lose more than ``max_losses`` of the cases its retained
baseline got right, nor of those its current version gets right. Versions and judges must answer a case alike
whenever asked, which is what lets the current versions' answers be kept between proposals.
"""
from __future__ import annotations

import math
from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from nca import native
from nca.evidence import Issuers
from nca.memory import MemoryBackend, MemoryRecord
from nca.objects import Attestation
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
        if not all(0 <= route < len(self) and self._is_library(version) for route, version in candidates.items()):
            raise IndexError("a candidate names no route or no library")
        for route, version in candidates.items():
            self._candidates[route] = version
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
