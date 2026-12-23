"""Ways to a goal over predictions, written in Python: what the tests compare the kernel with (THEORY §89.4)."""

from __future__ import annotations

from collections import Counter, deque
from collections.abc import Callable, Collection, Hashable, Mapping, Sequence
from heapq import heappop, heappush
from itertools import count
from math import inf
from typing import Generic, TypeVar

from nca.planner.dynamics import PlannedAction
from nca.runtime import BudgetExceeded, UnresolvedRequest

S = TypeVar("S")
A = TypeVar("A")
T = TypeVar("T")


def _search(initial: S, root: Hashable, goal: Callable[[S], bool], actions: Sequence[A],
            predict: Callable[[S, A], S], key: Callable[[S], Hashable],
            max_calls: int, max_states: int, step: Callable[[Hashable, A], T]) -> deque[T] | None:
    pending = deque([(initial, root)])
    parents: dict[Hashable, tuple[Hashable, A] | None] = {root: None}
    calls = 0
    while pending:
        state, current = pending.popleft()
        for action in actions:
            if calls >= max_calls:
                raise BudgetExceeded("prediction-call budget exhausted")
            calls += 1
            try:
                successor = predict(state, action)
            except UnresolvedRequest:
                continue
            if goal(successor):
                path = deque([step(current, action)])
                while (edge := parents[current]) is not None:
                    current, previous_action = edge
                    path.appendleft(step(current, previous_action))
                return path
            identity = key(successor)
            if identity in parents:
                continue
            if len(parents) >= max_states:
                raise BudgetExceeded("retained-state budget exhausted")
            parents[identity] = (current, action)
            pending.append((successor, identity))
    return None


def plan_actions(initial: S, goal: Callable[[S], bool], actions: Sequence[A],
                 predict: Callable[[S, A], S], *, key: Callable[[S], Hashable],
                 max_calls: int, max_states: int) -> tuple[A, ...] | None:
    """Find a shortest supported plan, or refuse within explicit resource bounds.

    State identities must be faithful for the supplied stationary model and
    goal. Unknown predictions raise UnresolvedRequest and create no edge.
    Budget exhaustion raises BudgetExceeded, rather than proving no plan.
    This function assigns no confidence to a model or its selected trajectory.
    """
    if goal(initial):
        return ()
    path = _search(initial, key(initial), goal, actions, predict, key, max_calls, max_states, lambda _, action: action)
    return None if path is None else tuple(path)


class PlanFollower(Generic[S, A]):
    """Reuse a supported shortest path while observations match its predicted state keys.

    Bind one goal, ordered action set, stationary predictor and faithful key
    function per follower. Invalidate after changing the goal or model.
    Each new search has its own call and state limits.
    """

    def __init__(self, goal: Callable[[S], bool], actions: Sequence[A], predict: Callable[[S, A], S], *,
                 key: Callable[[S], Hashable], max_calls: int, max_states: int) -> None:
        self._goal, self._actions, self._predict, self._key = goal, tuple(actions), predict, key
        self._max_calls, self._max_states = max_calls, max_states
        self._steps: deque[PlannedAction[A]] = deque()

    def invalidate(self) -> None:
        self._steps.clear()

    def _match_key(self, identity: Hashable) -> PlannedAction[A] | None:
        if self._steps:
            if self._steps[0].state_key == identity:
                return self._steps[0]
            self._steps.popleft()
            if self._steps and self._steps[0].state_key == identity:
                return self._steps[0]
            self.invalidate()
        return None

    def match(self, observed: S) -> PlannedAction[A] | None:
        """Check a retained step without making prediction calls. Discard a mismatched plan."""
        if self._goal(observed):
            self.invalidate()
            return None
        return self._match_key(self._key(observed))

    def propose(self, observed: S) -> PlannedAction[A] | None:
        """Return the next proposal, or None at the goal. An unsupported path raises UnresolvedRequest."""
        if self._goal(observed):
            self.invalidate()
            return None
        identity = self._key(observed)
        matched = self._match_key(identity)
        if matched is not None:
            return matched
        path = _search(observed, identity, self._goal, self._actions, self._predict, self._key,
                       self._max_calls, self._max_states, PlannedAction)
        if path is None:
            raise UnresolvedRequest("no supported path to the goal")
        self._steps = path
        return self._steps[0]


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
