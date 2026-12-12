"""Goals within goals: ways planned through waypoints (THEORY §89.4).

A goal too far for one bounded search is reached through waypoints: states that the ways to earlier goals
passed through, learned by counting them with the steps those ways still had to go. The search looks from each
waypoint reached only as far as ``reach`` for the goal and for other waypoints, going on from the waypoint with
the fewest steps left, so a way of ``k`` legs costs about ``k`` searches of depth ``reach`` rather than one of
the whole length (89.6). States, actions and the prediction of what an action does are the
caller's.
"""

from __future__ import annotations

from collections import Counter, deque
from collections.abc import Callable, Collection, Hashable, Mapping, Sequence
from heapq import heappop, heappush
from itertools import count
from math import inf
from typing import TypeVar

from nca.runtime import BudgetExceeded, UnresolvedRequest

S = TypeVar("S")
A = TypeVar("A")


class Waypoints:
    """States counted by how many of the ways that reached a goal passed through them, with how many steps
    those ways still had to go from each."""

    def __init__(self) -> None:
        self.passed: Counter[Hashable] = Counter()
        self.left: dict[Hashable, float] = {}
        self.ways = 0

    def learn(self, way: Sequence[Hashable]) -> None:
        """Count each state a way passed through, once, leaving out where it began and ended."""
        self.ways += 1
        firsts: dict[Hashable, int] = {}
        for index, state in enumerate(way[1:-1], start=1):
            firsts.setdefault(state, len(way) - 1 - index)
        for state, left in firsts.items():
            self.passed[state] += 1
            self.left[state] = self.left.get(state, 0.0) + (left - self.left.get(state, 0.0)) / self.passed[state]

    def most(self, share: float) -> dict[Hashable, float]:
        """The states passed by at least ``share`` of the ways, each with the steps the ways had left from it."""
        return {state: self.left[state] for state, count in self.passed.items() if count >= share * self.ways}


def _near(start: S, goal: Callable[[S], bool], marks: Collection[Hashable], actions: Sequence[A],
          predict: Callable[[S, A], S], key: Callable[[S], Hashable], reach: int, spent: list[int],
          max_calls: int) -> tuple[list[A] | None, dict[Hashable, tuple[S, list[A]]], bool]:
    """Ways of at most ``reach`` steps from ``start`` to the goal and to each marked state, and whether the
    reach cut the search short."""
    seen = {key(start)}
    frontier: deque[tuple[S, list[A]]] = deque([(start, [])])
    found: dict[Hashable, tuple[S, list[A]]] = {}
    cut = False
    while frontier:
        state, way = frontier.popleft()
        if len(way) >= reach:
            cut = True
            continue
        for action in actions:
            if spent[0] >= max_calls:
                raise BudgetExceeded("prediction-call budget exhausted")
            spent[0] += 1
            try:
                after = predict(state, action)
            except UnresolvedRequest:
                continue
            longer = way + [action]
            if goal(after):
                return longer, found, cut
            identity = key(after)
            if identity in seen:
                continue
            seen.add(identity)
            if identity in marks:
                found[identity] = (after, longer)
            frontier.append((after, longer))
    return None, found, cut


def plan_through(initial: S, goal: Callable[[S], bool], actions: Sequence[A], predict: Callable[[S, A], S],
                 key: Callable[[S], Hashable], waypoints: Mapping[Hashable, float], *, reach: int,
                 max_calls: int) -> list[A] | None:
    """A way to the goal in legs of at most ``reach`` steps, each ending at a waypoint or at the goal. The legs
    are searched from the waypoint reached with the fewest steps left first, as ``waypoints`` gives them. After
    all shorter searches, retry each truncated leg with twice the reach (§49.3). Return None if the
    search exhausts the reachable states."""
    if reach < 1 or max_calls < 0:
        raise ValueError("legs need a positive reach and calls a budget")
    if goal(initial):
        return []
    spent, order = [0], count()
    reached = {key(initial)}
    frontier: list[tuple[int, float, int, S, list[A]]] = [(reach, -inf, next(order), initial, [])]
    while frontier:
        far, estimate, _, state, way = heappop(frontier)
        last, found, cut = _near(state, goal, waypoints.keys() - reached, actions, predict, key, far, spent,
                                 max_calls)
        if last is not None:
            return way + last
        if cut:
            heappush(frontier, (2 * far, estimate, next(order), state, way))
        for identity, (after, leg) in found.items():
            reached.add(identity)
            heappush(frontier, (reach, waypoints[identity], next(order), after, way + leg))
    return None
