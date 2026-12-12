"""Install a finite stationary callback model for native inverse planning (§92.2)."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Sequence
from typing import Generic, TypeVar

from nca import native
from nca.planner.agency import Model

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)


class InverseBatch(Generic[S, A]):
    """A snapshot of paths and the model they query. Reinstall after changing callbacks."""

    def __init__(self, actions: Sequence[A], model: Model[S, A], features: Callable[[S], Sequence[float]],
                 paths: Sequence[tuple[Sequence[S], Sequence[A]]], width: int, spread: float,
                 *, query: tuple[S, int] | None = None) -> None:
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("inverse planning requires the native planning extension")
        self._kernel = kernel
        self._spread = spread
        self._width = width
        self._initial = array("d", [0.]) * width
        columns = {action: i for i, action in enumerate(dict.fromkeys(actions))}
        self._actions = len(columns)
        horizon = max((len(moves) for _, moves in paths), default=0)
        if query is not None:
            if paths or query[1] < 1:
                raise ValueError("a policy query needs a positive horizon and no observations")
            horizon = query[1]
        layers: dict[int, list[S]] = {}
        for states, moves in paths:
            if len(states) != len(moves) + 1:
                raise ValueError("a path has one state more than it has moves")
            for index in range(len(moves)):
                layers.setdefault(len(moves) - index, []).append(states[index])

        # Snapshot each Python callback once per distinct input. Visiting roots
        # in decreasing horizon order avoids probing beyond the terminal layer.
        ids: dict[S, int] = {}
        self._root = -1
        if query is not None:
            ids[query[0]] = self._root = 0
        self._targets = array("q")
        self._chances = array("d")
        self._ends = array("q")
        reached: set[S] = set()
        pending: list[S] = list(ids)
        for left in range(horizon, 0, -1):
            if not pending and not layers:
                break
            for state in layers.pop(left, []):
                if state not in ids:
                    ids[state] = len(ids)
                    pending.append(state)
            following: list[S] = []
            for state in pending:
                for action in columns:
                    for target, chance in model(state, action).items():
                        if target not in ids:
                            ids[target] = len(ids)
                            following.append(target)
                        reached.add(target)
                        self._targets.append(ids[target])
                        self._chances.append(chance)
                    self._ends.append(len(self._targets))
            pending = following
        # Even a prior-only batch carries one physical row per action.
        if not ids:
            self._ends.extend([0] * self._actions)
        self._ends.extend(array("q", [len(self._targets)]) * (len(pending) * self._actions))
        self._features = array("d") if ids else self._initial
        for state in ids:
            row = features(state) if state in reached else self._initial
            if len(row) != width:
                raise ValueError("feature width must match the weight vector")
            self._features.extend(row)
        self._bases = {state: index * self._actions for state, index in ids.items()}
        self._columns = columns
        self._choices, self._boundaries = self._pack(paths)
        self._query_limits = array("q", [0]) * (horizon if query else 0)

    def _pack(self, paths: Sequence[tuple[Sequence[S], Sequence[A]]]) -> tuple[list[int], list[int]]:
        bases, columns = self._bases, self._columns
        choices: list[int] = []
        boundaries: list[int] = []
        for states, moves in paths:
            if len(states) != len(moves) + 1:
                raise ValueError("a path has one state more than it has moves")
            choices.extend([bases[states[i]] + columns[action] for i, action in enumerate(moves)])
            boundaries.append(len(choices))
        return choices, boundaries or [0]

    def _run(self, weights: Sequence[float], rate: float, rounds: int,
             evidence: tuple[list[int], list[int]] | None = None) -> list[float]:
        if len(weights) != self._width:
            raise ValueError("weight vector must match the installed feature width")
        try:
            values: list[float]
            if self._root >= 0:
                values = self._kernel.inverse(
                    self._actions, self._ends, self._targets, self._chances, self._features,
                    (), self._query_limits, self._root, weights, self._spread, rate, rounds)
            else:
                choices, boundaries = evidence or (self._choices, self._boundaries)
                values = self._kernel.inverse_paths(
                    self._actions, self._ends, self._targets, self._chances, self._features,
                    choices, boundaries, weights, self._spread, rate, rounds)
        except self._kernel.PlanningError as error:
            raise ValueError(f"invalid inverse planning input or nonfinite update: {error}") from error
        return values

    def evaluate(self, weights: Sequence[float]) -> tuple[float, list[float]]:
        """Log likelihood and gradient including the Gaussian prior in the gradient only."""
        values = self._run(weights, 0., 0)
        return values[0], values[1:1 + self._width]

    def prediction(self, weights: Sequence[float]) -> tuple[list[float], list[float]]:
        """Expected features and action probabilities for the installed query."""
        if self._root < 0:
            raise ValueError("no query installed")
        values = self._run(weights, 0., 0)
        split = 1 + 2 * self._width
        return values[1 + self._width:split], values[split:]

    def fit(self, paths: Sequence[tuple[Sequence[S], Sequence[A]]] | None = None, *,
            rate: float = .1, rounds: int = 100) -> list[float]:
        """Fit from zero on the original or new paths covered by the installed model."""
        if self._root >= 0 or (paths is not None and len(paths) == 0):
            raise ValueError("a fit needs observed paths")
        if rounds <= 0:
            return self._initial.tolist()
        return self._run(self._initial, rate, rounds, None if paths is None else self._pack(paths))
