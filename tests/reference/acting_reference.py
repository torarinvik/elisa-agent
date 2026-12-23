"""Choices, watched goals and the soft policy of inverse planning, written in Python: what the tests compare the kernels
with (THEORY §90, §92)."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Iterator, Mapping, Sequence
from math import exp, fsum, isfinite, log
from typing import Generic, TypeVar

from nca.planner.agency import Choice, Model

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
G = TypeVar("G", bound=Hashable)
E = TypeVar("E", bound=Hashable)

Path = tuple[Sequence[S], Sequence[A]]


def reachable(start: S, actions: Iterable[A], model: Model[S, A], steps: int) -> frozenset[S]:
    """The states reachable with a positive chance after exactly ``steps`` steps."""
    moves = tuple(actions)
    here = {start}
    for _ in range(steps):
        here = {after for state in here for action in moves
                for after, chance in model(state, action).items() if chance > 0.0}
    return frozenset(here)


class Plans(Generic[S, A]):
    """The most a value can be expected to reach in a model with some steps left, and the action that reaches
    it, the first of those that tie; worked out for the states asked about, and kept. The value is that of the
    last state or, ``along``, the sum over every state reached, so that sooner is better."""

    def __init__(self, actions: Sequence[A], model: Model[S, A], value: Callable[[S], float], *,
                 along: bool = False) -> None:
        self.actions, self.model, self.value, self.along = tuple(actions), model, value, along
        self._best: dict[tuple[S, int], tuple[float, A]] = {}

    def worth_of(self, state: S, action: A, left: int) -> float:
        """What taking ``action`` from ``state`` with ``left`` steps to go, and acting best after, is worth."""
        return fsum(chance * ((self.value(after) if self.along else 0.0) + self.worth(after, left - 1))
                    for after, chance in self.model(state, action).items())

    def _solve(self, state: S, left: int) -> tuple[float, A]:
        key = (state, left)
        if key not in self._best:
            self._best[key] = max(((self.worth_of(state, action, left), action) for action in self.actions),
                                  key=lambda pair: pair[0])
        return self._best[key]

    def worth(self, state: S, left: int) -> float:
        """What acting best from ``state`` with ``left`` steps to go is worth."""
        if left == 0:
            return 0.0 if self.along else self.value(state)
        return self._solve(state, left)[0]

    def action(self, state: S, left: int) -> A:
        """The best action from ``state`` with ``left`` steps to go (at least one)."""
        return self._solve(state, left)[1]


def judged(start: S, choose: Callable[[S, int], A], model: Model[S, A], value: Callable[[S], float],
           steps: int) -> float:
    """What following ``choose`` (state, steps left) from ``start`` for ``steps`` steps is worth in ``model``."""
    kept: dict[tuple[S, int], float] = {}

    def worth(state: S, left: int) -> float:
        if left == 0:
            return value(state)
        if (state, left) not in kept:
            action = choose(state, left)
            kept[(state, left)] = fsum(chance * worth(after, left - 1)
                                       for after, chance in model(state, action).items())
        return kept[(state, left)]

    return worth(start, steps)


def meaningful_choice(start: S, actions: Sequence[A], goals: Mapping[G, float], value: Callable[[G, S], float],
                      steps: int, *, alone: Model[S, A], among: Model[S, A], held: Model[S, A],
                      default: A) -> Choice:
    """The parts of an entity's choice from ``start`` over ``steps`` steps (90.1). ``alone`` is the world as it
    is with others not acting, ``among`` with others acting, ``held`` as the entity believes it; ``default``
    is what the entity does at every step if it does not choose."""
    if steps < 1:
        raise ValueError("a choice takes at least one step")
    total = fsum(goals.values())
    if total <= 0.0 or any(weight < 0.0 for weight in goals.values()):
        raise ValueError("goals need weights of no less than nought and a positive total")
    outcomes = reachable(start, actions, alone, steps)
    best = reach = understood = free = fixed = 0.0
    for goal, weight in goals.items():
        def worth(state: S, goal: G = goal) -> float:
            return value(goal, state)

        share = weight / total
        believed = Plans(actions, held, worth)
        best += share * max(worth(state) for state in outcomes)
        reach += share * Plans(actions, alone, worth).worth(start, steps)
        understood += share * judged(start, believed.action, alone, worth, steps)
        free += share * judged(start, believed.action, among, worth, steps)
        fixed += share * judged(start, lambda state, left: default, among, worth, steps)
    return Choice(log(len(outcomes)), best, reach, understood, free, fixed)


def _soft(scores: Mapping[A, float]) -> dict[A, float]:
    top = max(scores.values())
    raw = {action: exp(score - top) for action, score in scores.items()}
    total = fsum(raw.values())
    return {action: value / total for action, value in raw.items()}


def _log_chance(scores: Mapping[A, float], action: A) -> float:
    top = max(scores.values())
    return (scores[action] - top) - log(fsum(exp(value - top) for value in scores.values()))


class Watching(Generic[G, S, A]):
    """The weights of the goals another may have, narrowed by each move it is seen to make (92.1)."""

    def __init__(self, goals: Mapping[G, float], actions: Sequence[A], model: Model[S, A],
                 value: Callable[[G, S], float], *, sureness: float, along: bool = False) -> None:
        if not isfinite(sureness) or sureness < 0.0 or not goals or not actions:
            raise ValueError("need goals, actions and finite nonnegative sureness")
        self.actions, self.model, self.sureness = tuple(actions), model, sureness
        self._value, self._along = value, along
        def valued(goal: G) -> Callable[[S], float]:
            return lambda state: value(goal, state)

        self._plans = {goal: Plans(self.actions, model, valued(goal), along=along) for goal in goals}
        self._prior = dict(goals)
        self.afresh()

    def afresh(self, goals: Mapping[G, float] | None = None) -> None:
        """Weigh anew from ``goals``, or from the first weights, keeping what was planned: for another whose
        goal may have changed."""
        weights = self._prior if goals is None else goals
        if (set(weights) != set(self._plans) or not any(weights.values())
                or any(not isfinite(weight) or weight < 0.0 for weight in weights.values())):
            raise ValueError("planned goals need finite nonnegative weights with positive total")
        self._log = {goal: log(weight) if weight > 0.0 else float("-inf") for goal, weight in weights.items()}

    def chances(self, goal: G, state: S, left: int) -> dict[A, float]:
        """The chance of each move from ``state`` with ``left`` steps to go, were ``goal`` the other's."""
        return _soft(self._scores(goal, state, left))

    def _scores(self, goal: G, state: S, left: int) -> dict[A, float]:
        if left < 1:
            raise ValueError("a move needs at least one step left")
        plans = self._plans[goal]
        worths = {action: plans.worth_of(state, action, left) for action in self.actions}
        if not all(isfinite(worth) for worth in worths.values()):
            raise ValueError("move values must be finite")
        if self.sureness == 0.0:
            return dict.fromkeys(worths, 0.0)

        # Subtract the common offset before scaling, so the best score is
        # exactly zero even when sureness times the absolute worth overflows.
        best = max(worths.values())
        scores = {}
        for action, worth in worths.items():
            difference = worth - best
            if isfinite(difference) or self.sureness >= 1.0:
                scores[action] = self.sureness * difference
            else:
                scores[action] = self.sureness * worth - self.sureness * best
        return scores

    def seen(self, state: S, action: A, left: int) -> None:
        """Weigh the goals by a move seen from ``state`` with ``left`` steps to go."""
        updated = {goal: weight + _log_chance(self._scores(goal, state, left), action)
                   for goal, weight in self._log.items() if isfinite(weight)}
        top = max(updated.values())
        if not isfinite(top):
            raise ValueError("no goal weighed gives the moves seen a chance")
        self._log.update({goal: value - top for goal, value in updated.items()})

    def weights(self) -> dict[G, float]:
        return _soft(self._log)

    def expected(self, state: S, left: int) -> dict[A, float]:
        """The chance of each next move, over the goals as weighed."""
        mixed = dict.fromkeys(self.actions, 0.0)
        for goal, weight in self.weights().items():
            if weight > 0.0:
                for action, chance in self.chances(goal, state, left).items():
                    mixed[action] += weight * chance
        return mixed


class MaximumEntropy(Generic[S, A]):
    """Weights on features of states, fitted to paths by the soft policy of greatest causal entropy (92.2)."""

    def __init__(self, actions: Sequence[A], model: Model[S, A], features: Callable[[S], Sequence[float]], *,
                 spread: float = 10.0) -> None:
        if not actions or not isfinite(spread) or spread <= 0:
            raise ValueError("need actions and a finite positive prior width")
        self.actions, self.model, self.features, self.spread = tuple(actions), model, features, spread

    def _values(self, weights: Sequence[float]) -> Callable[[S, int], dict[A, float]]:
        """The soft worth of each move from a state with some steps to go, worked out as asked and kept."""
        kept: dict[tuple[S, int], dict[A, float]] = {}

        def reward(state: S) -> float:
            return fsum(weight * feature for weight, feature in zip(weights, self.features(state), strict=True))

        def soft_value(state: S, left: int) -> float:
            if left == 0:
                return 0.0
            scores = moves(state, left)
            top = max(scores.values())
            return top + log(fsum(exp(score - top) for score in scores.values()))

        def moves(state: S, left: int) -> dict[A, float]:
            if (state, left) not in kept:
                kept[(state, left)] = {action: fsum(chance * (reward(after) + soft_value(after, left - 1))
                                                    for after, chance in self.model(state, action).items())
                                       for action in self.actions}
            return kept[(state, left)]

        return moves

    def policy(self, weights: Sequence[float]) -> Callable[[S, int], dict[A, float]]:
        """The soft policy for ``weights``: the chance of each move from a state with some steps to go."""
        moves = self._values(weights)
        return lambda state, left: _soft(moves(state, left))

    def expected_features(self, weights: Sequence[float], start: S, steps: int) -> list[float]:
        """The features the soft policy is expected to pass through, summed over ``steps`` steps from ``start``."""
        if steps < 0:
            raise ValueError("steps must be nonnegative")
        if not steps:
            return [0.0] * len(weights)
        _, expected = self._derivatives(weights)(start, steps)
        return expected

    def _derivatives(self, weights: Sequence[float]
                     ) -> Callable[[S, int], tuple[dict[A, list[float]], list[float]]]:
        """Differentiate the soft Bellman recursion, sharing suffixes across observations."""
        chosen = self.policy(weights)
        kept: dict[tuple[S, int], tuple[dict[A, list[float]], list[float]]] = {}

        def derivatives(state: S, left: int) -> tuple[dict[A, list[float]], list[float]]:
            key = (state, left)
            if key in kept:
                return kept[key]
            policy = chosen(state, left)
            conditional = {action: [0.0] * len(weights) for action in policy}
            for action, counts in conditional.items():
                for after, chance in self.model(state, action).items():
                    future = derivatives(after, left - 1)[1] if left > 1 else [0.0] * len(weights)
                    for i, (feature, later) in enumerate(zip(self.features(after), future, strict=True)):
                        counts[i] += chance * (feature + later)
            expected = [fsum(prob * conditional[action][i] for action, prob in policy.items())
                        for i in range(len(weights))]
            kept[key] = conditional, expected
            return kept[key]

        return derivatives

    def _observations(self, paths: Sequence[Path[S, A]]) -> Iterator[tuple[S, A, int]]:
        for states, moves in paths:
            if len(states) != len(moves) + 1:
                raise ValueError("a path has one state more than it has moves")
            for index, action in enumerate(moves):
                yield states[index], action, len(moves) - index

    def likelihood(self, weights: Sequence[float], paths: Sequence[Path[S, A]]) -> float:
        """The log chance of the moves taken in ``paths`` under the soft policy for ``weights``."""
        scores = self._values(weights)
        return fsum(_log_chance(scores(state, left), action)
                    for state, action, left in self._observations(paths))

    def gradient(self, weights: Sequence[float], paths: Sequence[Path[S, A]]) -> list[float]:
        """Sum the derivatives of the observed log policies and the Gaussian log prior (§92.2)."""
        derivatives = self._derivatives(weights)
        gradient = [-weight / self.spread / self.spread for weight in weights]
        for state, action, left in self._observations(paths):
            conditional, expected = derivatives(state, left)
            for i, count in enumerate(conditional[action]):
                gradient[i] += count - expected[i]
        return gradient

    def fit(self, paths: Sequence[Path[S, A]], *, rate: float = 0.1, rounds: int = 100) -> list[float]:
        """Weights fitted to ``paths`` by ``rounds`` steps up the gradient, each ``rate`` times it."""
        if len(paths) == 0 or len(paths[0][0]) == 0:
            raise ValueError("there must be a path to fit")
        weights = [0.0] * len(self.features(paths[0][0][0]))
        for _ in range(rounds):
            weights = [weight + rate * step for weight, step in zip(weights, self.gradient(weights, paths), strict=True)]
        return weights


def shortfall(levels: Mapping[E, float], floors: Mapping[E, float], slack: float = 1e-9) -> float:
    """How far, in all, the levels fall below the floors, not counting falls within ``slack``."""
    return fsum(floor - levels[entity] for entity, floor in floors.items() if floor - levels[entity] > slack)


def floored(options: Mapping[A, Mapping[E, float]], floors: Mapping[E, float], slack: float = 1e-9) -> A:
    """Of the actions that keep every entity at or above its floor, the one of greatest total; where none does,
    the one of least shortfall, then of greatest total (90.4). The first of those that tie."""
    if not options:
        raise ValueError("there is nothing to choose from")
    kept = [action for action, levels in options.items() if shortfall(levels, floors, slack) == 0.0]
    if kept:
        return max(kept, key=lambda action: fsum(options[action].values()))
    return min(options, key=lambda action: (shortfall(options[action], floors, slack),
                                            -fsum(options[action].values())))


def priced(levels: Mapping[E, float], floors: Mapping[E, float], price: float, slack: float = 1e-9) -> float:
    """The total less ``price`` for each unit of shortfall (90.5)."""
    return fsum(levels.values()) - price * shortfall(levels, floors, slack)


def least_price(options: Mapping[A, Mapping[E, float]], floors: Mapping[E, float], slack: float = 1e-9) -> float:
    """The price above which ``priced`` chooses as ``floored`` does among ``options`` where one keeps every
    floor (90.5): the spread of the totals over the least shortfall; nought where no action misses a floor."""
    missed = [short for short in (shortfall(levels, floors, slack) for levels in options.values()) if short > 0.0]
    if not missed:
        return 0.0
    totals = [fsum(levels.values()) for levels in options.values()]
    return (max(totals) - min(totals)) / min(missed)
