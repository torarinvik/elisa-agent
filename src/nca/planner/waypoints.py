"""Goals within goals: ways planned through waypoints (THEORY §89.4).

A goal too far for one bounded search is reached through waypoints: states that the ways to earlier goals
passed through, learned by counting them with the steps those ways still had to go. The search looks from each
waypoint reached only as far as ``reach`` for the goal and for other waypoints, going on from the waypoint with
the fewest steps left, so a way of ``k`` legs costs about ``k`` searches of depth ``reach`` rather than one of
the whole length (89.6). States, actions and the prediction of what an action does are the
caller's.
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Mapping, Sequence
from typing import TypeVar

from nca import native
from nca.planner.dynamics import Predictions

S = TypeVar("S")
A = TypeVar("A")


class Waypoints:
    """States counted by how many of the ways that reached a goal passed through them, with how many steps
    those ways still had to go from each."""

    def __init__(self) -> None:
        self._kernel = native.required("wayfinding")
        self._counts = self._kernel.waypoint_counts()
        self._numbers: dict[Hashable, int] = {}
        self._states: list[Hashable] = []

    @property
    def ways(self) -> int:
        """How many ways it has learned from."""
        return self._kernel.ways(self._counts)

    def learn(self, way: Sequence[Hashable]) -> None:
        """Count each state a way passed through, once, leaving out where it began and ended."""
        self._kernel.learn(self._counts, way, self._numbers, self._states)

    def most(self, share: float) -> dict[Hashable, float]:
        """The states passed by at least ``share`` of the ways, each with the steps the ways had left from it."""
        passed: dict[Hashable, float] = {}
        self._kernel.most(self._counts, share, self._states, passed)
        return passed


def plan_through(initial: S, goal: Callable[[S], bool], actions: Sequence[A], predict: Callable[[S, A], S],
                 key: Callable[[S], Hashable], waypoints: Mapping[Hashable, float], *, reach: int,
                 max_calls: int) -> list[A] | None:
    """A way to the goal in legs of at most ``reach`` steps, each ending at a waypoint or at the goal. The legs
    are searched from the waypoint reached with the fewest steps left first, as ``waypoints`` gives them. After
    all shorter searches, retry each truncated leg with twice the reach (§49.3). Return None if the
    search exhausts the reachable states."""
    if reach < 1 or max_calls < 0:
        raise ValueError("legs need a positive reach and calls a budget")
    predictions, way = Predictions(goal, actions, predict, key), list[A]()
    found = predictions(predictions.kernel.through, predictions.asked, initial, waypoints, reach, max_calls, way)
    return way if found else None
