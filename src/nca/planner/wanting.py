"""What others want, from what they do (THEORY §92).

``Watching`` weighs the goals another may have by its moves (92.1). Under each goal it is taken to act nearly
best, choosing a move with chance growing as ``exp(sureness × worth)``, where the worth is planned as in §90
in the watcher's model of how the other's moves go, of the last state or, ``along``, of every state reached. The weights can serve as the goals of
``meaningful_choice``, and ``expected`` foretells the other's next move.

``MaximumEntropy`` fits weights on features of states to paths seen (92.2). It uses the soft policy of greatest
causal entropy, climbing the likelihood of the moves taken by its gradient: the difference between expected feature counts
conditional on each observed move and those under the policy. A Gaussian prior of width ``spread`` keeps the weights finite.

The other, its moves, the model, the goals and the features are the caller's.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterator, Mapping, Sequence
from functools import partial
from math import exp, fsum, isfinite, log
from types import BuiltinFunctionType, ModuleType
from typing import Generic, TypeVar

from nca import native
from nca.planner.agency import Model, Plans
from nca.planner.inverse import GoalBatch, InverseBatch

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
G = TypeVar("G", bound=Hashable)

Path = tuple[Sequence[S], Sequence[A]]


def _soft(scores: Mapping[A, float]) -> dict[A, float]:
    top = max(scores.values())
    raw = {action: exp(score - top) for action, score in scores.items()}
    total = fsum(raw.values())
    return {action: value / total for action, value in raw.items()}


def _log_chance(scores: Mapping[A, float], action: A) -> float:
    top = max(scores.values())
    return (scores[action] - top) - log(fsum(exp(value - top) for value in scores.values()))


class NativeWatching(Generic[G]):
    """Infer from signed integer triples with an application-supplied Elisa model.

    The goal order defines the zero-based indices passed to the model's
    valuation handler. Supplying states selects the finite model. Otherwise
    the handler discovers reachable states from the new evidence each call.
    """

    def __init__(self, goals: Mapping[G, float], actions: Sequence[int], model: ModuleType, *,
                 sureness: float, along: bool = False, states: Sequence[int] | None = None) -> None:
        if not goals or not isfinite(sureness) or sureness < 0:
            raise ValueError("need goals and finite nonnegative sureness")
        self._keys = tuple(goals)
        self._priors = array("d", (goals[key] for key in self._keys))
        if not any(self._priors) or any(w < 0 or not isfinite(w) for w in self._priors):
            raise ValueError("planned goals need finite nonnegative weights with positive total")
        name = "reachable" if states is None else "fresh"
        operation = getattr(model, name, None)
        failure = getattr(model, "PlanningError", None)
        if (not isinstance(model, ModuleType) or not isinstance(operation, BuiltinFunctionType)
                or operation.__self__ is not model or not isinstance(failure, type)
                or not issubclass(failure, Exception)):
            raise TypeError(f"expected an Elisa model exporting {name} and PlanningError")
        moves = self._labels(actions)
        self._infer = partial(operation, moves) if states is None else partial(operation, self._labels(states), moves)
        self._failure = failure
        self._sureness, self._along = sureness, along

    @staticmethod
    def _labels(labels: Sequence[int]) -> array[int]:
        result = array("q")
        for label in labels:
            if type(label) is not int:
                raise TypeError("native model labels must be integers")
            result.append(label)
        if not result or len(set(result)) != len(result):
            raise ValueError("native model labels must be nonempty and unique")
        return result

    def posterior_into(self, weights: array[float], events: array[int]) -> None:
        """Replace weights in goal order from flat (state, action, horizon) triples."""
        if not isinstance(events, array) or events.typecode != "q":
            raise TypeError("events must be an array of signed 64-bit integers")
        if not isinstance(weights, array) or weights.typecode != "d":
            raise TypeError("weights must be an array of doubles")
        try:
            self._infer(events, self._priors, self._sureness, self._along, weights)
        except self._failure as error:
            raise ValueError(f"native goal inference failed: {error}") from error

    def posterior(self, events: array[int]) -> dict[G, float]:
        """Return fresh posterior probabilities keyed by the original goals."""
        weights = array("d", [0.]) * len(self._keys)
        self.posterior_into(weights, events)
        return dict(zip(self._keys, weights, strict=True))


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

    def prepare(self, events: Sequence[tuple[S, A, int]]) -> GoalBatch[G, S, A]:
        """Snapshot the model and infer from many moves starting at the original prior."""
        return GoalBatch(self._prior, self.actions, self.model, self._value, events, self.sureness, self._along)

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

    @property
    def backend(self) -> str:
        """Report whether calls use Elisa or the independent Python reference."""
        return "elisa" if native.load("planning") is not None else "python"

    def prepare(self, paths: Sequence[Path[S, A]]) -> InverseBatch[S, A]:
        """Install stationary callbacks and observations for repeated native fits."""
        if len(paths) == 0 or len(paths[0][0]) == 0:
            raise ValueError("there must be a path with an initial state")
        return InverseBatch(self.actions, self.model, self.features, paths,
                            len(self.features(paths[0][0][0])), self.spread)

    def _query(self, weights: Sequence[float], state: S, left: int) -> tuple[list[float], list[float]]:
        return InverseBatch(self.actions, self.model, self.features, (), len(weights), self.spread,
                            query=(state, left)).prediction(weights)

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
        if self.backend == "elisa":
            actions = tuple(dict.fromkeys(self.actions))

            def predict(state: S, left: int) -> dict[A, float]:
                return dict(zip(actions, self._query(weights, state, left)[1], strict=True))

            return predict
        moves = self._values(weights)
        return lambda state, left: _soft(moves(state, left))

    def expected_features(self, weights: Sequence[float], start: S, steps: int) -> list[float]:
        """The features the soft policy is expected to pass through, summed over ``steps`` steps from ``start``."""
        if steps < 0:
            raise ValueError("steps must be nonnegative")
        if not steps:
            return [0.0] * len(weights)
        if self.backend == "elisa":
            return self._query(weights, start, steps)[0]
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
        if self.backend == "elisa":
            return InverseBatch(self.actions, self.model, self.features, paths,
                                len(weights), self.spread).evaluate(weights)[0]
        scores = self._values(weights)
        return fsum(_log_chance(scores(state, left), action)
                    for state, action, left in self._observations(paths))

    def gradient(self, weights: Sequence[float], paths: Sequence[Path[S, A]]) -> list[float]:
        """Sum the derivatives of the observed log policies and the Gaussian log prior (§92.2)."""
        if self.backend == "elisa":
            return InverseBatch(self.actions, self.model, self.features, paths,
                                len(weights), self.spread).evaluate(weights)[1]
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
        if self.backend == "elisa" and rounds > 0:
            return self.prepare(paths).fit(rate=rate, rounds=rounds)
        weights = [0.0] * len(self.features(paths[0][0][0]))
        for _ in range(rounds):
            weights = [weight + rate * step for weight, step in zip(weights, self.gradient(weights, paths), strict=True)]
        return weights
