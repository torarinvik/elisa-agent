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
from collections.abc import Callable, Hashable, Mapping, Sequence
from functools import partial
from math import isfinite
from types import BuiltinFunctionType, ModuleType
from typing import Generic, TypeVar

from nca.held import Held
from nca.planner.asked import Asked, Model
from nca.planner.inverse import GoalBatch, InverseBatch

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
G = TypeVar("G", bound=Hashable)

Path = tuple[Sequence[S], Sequence[A]]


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


class Watching(Held, Generic[G, S, A], settled=("actions", "model", "sureness"), decided=("chances", "weights")):
    """The weights of the goals another may have, narrowed by each move it is seen to make (92.1)."""

    def __init__(self, goals: Mapping[G, float], actions: Sequence[A], model: Model[S, A],
                 value: Callable[[G, S], float], *, sureness: float, along: bool = False) -> None:
        if not isfinite(sureness) or sureness < 0.0 or not goals or not actions:
            raise ValueError("need goals, actions and finite nonnegative sureness")
        self.actions, self.model, self.sureness = tuple(dict.fromkeys(actions)), model, sureness
        self._value, self._along = value, along
        self._prior = dict(goals)
        self._goals = {goal: place for place, goal in enumerate(goals)}
        self._moves = {action: place for place, action in enumerate(self.actions)}
        self._asked = Asked[S]((model,) * len(self.actions), self.actions, value, tuple(goals))
        self._watched = self._asked(self._asked.kernel.watched_goals, array("d", goals.values()), len(self.actions),
                                    sureness, along)

    def prepare(self, events: Sequence[tuple[S, A, int]]) -> GoalBatch[G, S, A]:
        """Snapshot the model and infer from many moves starting at the original prior."""
        return GoalBatch(self._prior, self.actions, self.model, self._value, events, self.sureness, self._along)

    def afresh(self, goals: Mapping[G, float] | None = None) -> None:
        """Weigh anew from ``goals``, or from the first weights, keeping what was planned: for another whose
        goal may have changed."""
        weights = self._prior if goals is None else goals
        if weights.keys() != self._goals.keys():
            raise ValueError("planned goals need finite nonnegative weights with positive total")
        self._asked(self._asked.kernel.afresh, self._watched, array("d", (weights[goal] for goal in self._goals)))

    def chances(self, goal: G, state: S, left: int) -> dict[A, float]:
        """The chance of each move from ``state`` with ``left`` steps to go, were ``goal`` the other's."""
        chances = array("d", bytes(8 * len(self.actions)))
        self._asked(self._asked.kernel.chances, self._watched, self._asked.asked, self._goals[goal], state, left, chances)
        return dict(zip(self.actions, chances, strict=True))

    def seen(self, state: S, action: A, left: int) -> None:
        """Weigh the goals by a move seen from ``state`` with ``left`` steps to go."""
        self._asked(self._asked.kernel.seen, self._watched, self._asked.asked, state, self._moves[action], left)

    def weights(self) -> dict[G, float]:
        weights = array("d", bytes(8 * len(self._goals)))
        self._asked(self._asked.kernel.weights, self._watched, weights)
        return dict(zip(self._goals, weights, strict=True))

    def expected(self, state: S, left: int) -> dict[A, float]:
        """The chance of each next move, over the goals as weighed."""
        chances = array("d", bytes(8 * len(self.actions)))
        self._asked(self._asked.kernel.expected, self._watched, self._asked.asked, state, left, chances)
        return dict(zip(self.actions, chances, strict=True))


class MaximumEntropy(Held, Generic[S, A], decided=("gradient", "policy")):
    """Weights on features of states, fitted to paths by the soft policy of greatest causal entropy (92.2)."""

    def __init__(self, actions: Sequence[A], model: Model[S, A], features: Callable[[S], Sequence[float]], *,
                 spread: float = 10.0) -> None:
        if not actions or not isfinite(spread) or spread <= 0:
            raise ValueError("need actions and a finite positive prior width")
        self.actions, self.model, self.features, self.spread = tuple(actions), model, features, spread

    def prepare(self, paths: Sequence[Path[S, A]]) -> InverseBatch[S, A]:
        """Install stationary callbacks and observations for repeated native fits."""
        if len(paths) == 0 or len(paths[0][0]) == 0:
            raise ValueError("there must be a path with an initial state")
        return InverseBatch(self.actions, self.model, self.features, paths,
                            len(self.features(paths[0][0][0])), self.spread)

    def _query(self, weights: Sequence[float], state: S, left: int) -> tuple[list[float], list[float]]:
        return InverseBatch(self.actions, self.model, self.features, (), len(weights), self.spread,
                            query=(state, left)).prediction(weights)

    def policy(self, weights: Sequence[float]) -> Callable[[S, int], dict[A, float]]:
        """The soft policy for ``weights``: the chance of each move from a state with some steps to go."""
        actions = tuple(dict.fromkeys(self.actions))

        def predict(state: S, left: int) -> dict[A, float]:
            return dict(zip(actions, self._query(weights, state, left)[1], strict=True))

        return predict

    def expected_features(self, weights: Sequence[float], start: S, steps: int) -> list[float]:
        """The features the soft policy is expected to pass through, summed over ``steps`` steps from ``start``."""
        if steps < 0:
            raise ValueError("steps must be nonnegative")
        return self._query(weights, start, steps)[0] if steps else [0.0] * len(weights)

    def likelihood(self, weights: Sequence[float], paths: Sequence[Path[S, A]]) -> float:
        """The log chance of the moves taken in ``paths`` under the soft policy for ``weights``."""
        return InverseBatch(self.actions, self.model, self.features, paths,
                            len(weights), self.spread).evaluate(weights)[0]

    def gradient(self, weights: Sequence[float], paths: Sequence[Path[S, A]]) -> list[float]:
        """Sum the derivatives of the observed log policies and the Gaussian log prior (§92.2)."""
        return InverseBatch(self.actions, self.model, self.features, paths,
                            len(weights), self.spread).evaluate(weights)[1]

    def fit(self, paths: Sequence[Path[S, A]], *, rate: float = 0.1, rounds: int = 100) -> list[float]:
        """Weights fitted to ``paths`` by ``rounds`` steps up the gradient, each ``rate`` times it."""
        return self.prepare(paths).fit(rate=rate, rounds=rounds)
