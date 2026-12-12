"""Practice by progress (§87.3).

``Practice`` gives the next thing to practise: one not yet measured, else the one whose scores are moving
fastest for its cost, and at every so many turns the one longest unpractised, so that nothing is set aside
for good (87.4). What a thing is and what a score means are the host's. ``Windows`` measures progress from
scores alone; any object with its two methods serves in its place.
"""
from __future__ import annotations

from collections import deque
from collections.abc import Hashable, Mapping, Sequence
from math import fsum, isfinite
from typing import Protocol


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
        self.width = width
        self.scores: dict[Hashable, deque[float]] = {}

    def note(self, item: Hashable, score: float) -> None:
        """Take one score of a thing."""
        if not isfinite(score):
            raise ValueError("a score is finite")
        self.scores.setdefault(item, deque(maxlen=2 * self.width)).append(score)

    def of(self, item: Hashable) -> float | None:
        """The progress of a thing, or nothing before it has two windows of scores."""
        scores = self.scores.get(item, ())
        if len(scores) < 2 * self.width:
            return None
        earlier, latest = list(scores)[:self.width], list(scores)[self.width:]
        return abs(fsum(latest) - fsum(earlier)) / self.width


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
        self.turn = 0
        self.last: dict[Hashable, int] = {}

    def next(self, items: Sequence[Hashable]) -> Hashable:
        """The thing to practise at this turn, of those given."""
        if not items:
            raise ValueError("there is nothing to practise")
        self.turn += 1
        if self.turn % self.back == 0:
            chosen = min(items, key=lambda item: self.last.get(item, 0))
        else:
            moving = [(item, self.progress.of(item)) for item in items]
            unmeasured = [item for item, speed in moving if speed is None]
            chosen = unmeasured[0] if unmeasured else max(
                moving, key=lambda pair: (pair[1] or 0.0) / self.costs.get(pair[0], 1.0))[0]
        self.last[chosen] = self.turn
        return chosen

    def note(self, item: Hashable, score: float) -> None:
        """Take the score of a turn at a thing."""
        self.progress.note(item, score)
