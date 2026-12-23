"""Practice by progress (§87.3).

``Practice`` gives the next thing to practise: one not yet measured, else the one whose scores are moving
fastest for its cost, and at every so many turns the one longest unpractised, so that nothing is set aside
for good (87.4). What a thing is and what a score means are the host's. ``Windows`` measures progress from
scores alone; any object with its two methods serves in its place.
"""
from __future__ import annotations

from array import array
from collections.abc import Hashable, Mapping, Sequence
from math import isfinite
from typing import Final, Protocol

from nca.exploring.worth import kernel


class Progress(Protocol):
    """A measure of how fast things are moving."""

    def note(self, item: Hashable, score: float) -> None:
        """Take one score of a thing."""

    def of(self, item: Hashable) -> float | None:
        """How fast a thing is moving, not negative, or nothing where it cannot yet be said."""


class Windows:
    """Progress as the mean of the latest ``width`` scores less that of the ``width`` before, without sign."""

    def __init__(self, width: int = 8) -> None:
        if type(width) is not int or width < 1:
            raise ValueError("a window holds at least one score")
        self.width: Final = width
        self._numbers: dict[Hashable, int] = {}
        self._kernel = kernel()
        self._scores = self._kernel.open_scores(width)

    def note(self, item: Hashable, score: float) -> None:
        """Take one score of a thing."""
        if not isfinite(score):
            raise ValueError("a score is finite")
        self._kernel.note_score(self._scores, self._numbers.setdefault(item, len(self._numbers)), score)

    def of(self, item: Hashable) -> float | None:
        """The progress of a thing, or nothing before it has two windows of scores."""
        speed = self._kernel.progress(self._scores, self._numbers.get(item, -1))
        return None if speed < 0.0 else speed


class Practice:
    """What to practise next. Every ``back``-th turn returns to the thing longest unpractised; ``costs`` gives
    what a turn at a thing costs where turns differ, one where it gives none."""

    def __init__(self, progress: Progress | None = None, *, back: int = 8,
                 costs: Mapping[Hashable, float] | None = None) -> None:
        if type(back) is not int or back < 1:
            raise ValueError("a return comes every so many turns, at least every one")
        if not all(cost > 0.0 for cost in (costs or {}).values()):
            raise ValueError("a turn costs more than nothing")
        self.progress: Progress = Windows() if progress is None else progress
        self.back, self.costs = back, dict(costs or {})
        self._numbers: dict[Hashable, int] = {}
        self._kernel = kernel()
        self._kept = self._kernel.open_practice()

    @property
    def turn(self) -> int:
        """How many turns were given."""
        return self._kernel.practice_turn(self._kept)

    def next(self, items: Sequence[Hashable]) -> Hashable:
        """The thing to practise at this turn, of those given."""
        if not items:
            raise ValueError("there is nothing to practise")
        numbers = array("q", [self._numbers.setdefault(item, len(self._numbers)) for item in items])
        if self._kernel.begin_turn(self._kept, self.back):
            place = self._kernel.neglected(self._kept, numbers)
        else:
            speeds = [self.progress.of(item) for item in items]
            place = self._kernel.fastest(array("d", [-1.0 if speed is None else abs(speed) for speed in speeds]),
                                         array("d", [self.costs.get(item, 1.0) for item in items]))
        self._kernel.practised(self._kept, numbers[place])
        return items[place]

    def note(self, item: Hashable, score: float) -> None:
        """Take the score of a turn at a thing."""
        self.progress.note(item, score)
