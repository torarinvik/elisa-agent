"""Install finite stationary callback models for native goal inference and inverse planning (§92)."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import dataclass
from typing import Generic, TypeVar

from nca import native
from nca.planner.agency import Model

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
G = TypeVar("G", bound=Hashable)


@dataclass
class _TransitionRows(Generic[S]):
    ends: array[int]
    targets: array[int]
    chances: array[float]
    ids: dict[S, int]
    reached: set[S]


def _transitions(columns: Mapping[A, int], model: Model[S, A],
                 layers: dict[int, list[S]] | list[list[S]], horizon: int) -> _TransitionRows[S]:
    """Snapshot each callback input once, without probing past depth zero."""
    graph = _TransitionRows[S](array("q"), array("q"), array("d"), {}, set())
    pending: list[S] = []
    # A closed frontier can skip straight to the next observation. Dense
    # paths always have a root at every depth and need no extra schedule.
    starts = sorted(layers, reverse=True) if isinstance(layers, dict) and len(layers) < horizon else [horizon]
    for start in starts:
        if isinstance(layers, dict) and start not in layers:
            continue
        for left in range(start, 0, -1):
            observed = layers.pop() if isinstance(layers, list) else layers.pop(left, ())
            if not pending and not observed:
                break
            for state in observed:
                if state not in graph.ids:
                    graph.ids[state] = len(graph.ids)
                    pending.append(state)
            following: list[S] = []
            for state in pending:
                for action in columns:
                    for target, chance in model(state, action).items():
                        if target not in graph.ids:
                            graph.ids[target] = len(graph.ids)
                            following.append(target)
                        graph.reached.add(target)
                        graph.targets.append(graph.ids[target])
                        graph.chances.append(chance)
                    graph.ends.append(len(graph.targets))
            pending = following
        if not layers:
            break
    terminal = len(pending) if graph.ids else 1
    graph.ends.extend(array("q", [len(graph.targets)]) * (terminal * len(columns)))
    return graph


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
        boundaries = array("q", [0]) * len(paths)
        horizon = 0
        if query is not None:
            if paths or query[1] < 1:
                raise ValueError("a policy query needs a positive horizon and no observations")
            horizon = query[1]
            graph = _transitions(columns, model, {horizon: [query[0]]}, horizon)
        else:
            layers: list[list[S]] = []
            if kernel.install_paths(paths, layers, boundaries) < 0:
                raise ValueError("a path has one state more than it has moves")
            graph = _transitions(columns, model, layers, len(layers))
        self._targets, self._chances, self._ends = graph.targets, graph.chances, graph.ends
        self._root = graph.ids[query[0]] if query else -1
        self._features = array("d") if graph.ids else self._initial
        for state in graph.ids:
            row = features(state) if state in graph.reached else self._initial
            if len(row) != width:
                raise ValueError("feature width must match the weight vector")
            self._features.extend(row)
        self._bases = {state: index * self._actions for state, index in graph.ids.items()}
        self._columns = columns
        self._choices, self._boundaries = self._pack(paths, boundaries)
        self._query_limits = array("q", [0]) * (horizon if query else 0)

    def _pack(self, paths: Sequence[tuple[Sequence[S], Sequence[A]]],
              boundaries: array[int] | None = None) -> tuple[array[int], array[int]]:
        if boundaries is None:
            boundaries = array("q", [0]) * len(paths)
            if self._kernel.measure_paths(paths, boundaries) < 0:
                raise ValueError("a path has one state more than it has moves")
        if not boundaries:
            if len(paths):
                raise ValueError("path count changed during installation")
            return array("q"), array("q", [0])
        choices = array("q", [0]) * boundaries[-1]
        if not self._kernel.encode_paths(paths, self._bases, self._columns, choices, boundaries):
            raise ValueError("path lengths changed during encoding")
        return choices, boundaries

    def _run(self, weights: Sequence[float], rate: float, rounds: int,
             evidence: tuple[array[int], array[int]] | None = None) -> list[float]:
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


class GoalBatch(Generic[G, S, A]):
    """An installed stationary model and the moves observed under it (§92.1)."""

    def __init__(self, goals: Mapping[G, float], actions: Sequence[A], model: Model[S, A],
                 value: Callable[[G, S], float], events: Sequence[tuple[S, A, int]],
                 sureness: float, along: bool) -> None:
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("batch goal inference requires the native planning extension")
        self._kernel = kernel
        self._keys = tuple(goals)
        self._priors = array("d", goals.values())
        self._sureness, self._along = sureness, along
        self._columns = {action: i for i, action in enumerate(dict.fromkeys(actions))}
        layers: dict[int, list[S]] = {}
        for state, _, left in events:
            if left < 1:
                raise ValueError("a move needs at least one step left")
            layers.setdefault(left, []).append(state)
        graph = _transitions(self._columns, model, layers, max(layers, default=0))
        self._targets, self._chances, self._ends = graph.targets, graph.chances, graph.ends
        self._values = array("d")
        active = tuple(weight > 0.0 for weight in self._priors)
        for state in graph.ids:
            reached = state in graph.reached
            self._values.extend(value(goal, state) if reached and enabled else 0.0
                                for goal, enabled in zip(self._keys, active, strict=True))
        if not graph.ids:
            self._values.extend(0.0 for _ in goals)
        self._bases = {state: index * len(self._columns) for state, index in graph.ids.items()}
        self._requests = self.encode(events)

    def encode(self, events: Sequence[tuple[S, A, int]]) -> array[int]:
        """The events as the native filter reads them, for a caller that receives the same moves again or whose
        source gives them already encoded."""
        records = events if isinstance(events, (list, tuple)) else tuple(events)
        requests = array("q", [0]) * (2 * len(records))
        if not self._kernel.encode_observations(records, self._bases, self._columns, requests):
            raise ValueError("each observation needs a state, action and remaining horizon")
        return requests

    def posterior(self, events: Sequence[tuple[S, A, int]] | array[int] | None = None) -> dict[G, float]:
        """Weigh the initial goals after all events, with one native call."""
        weights = array("d", bytes(8 * len(self._keys)))
        self.posterior_into(weights, events)
        return dict(zip(self._keys, weights, strict=True))

    def posterior_into(self, weights: array[float],
                       events: Sequence[tuple[S, A, int]] | array[int] | None = None) -> None:
        """Write the goals' posterior weights, in the order of the goals given, into ``weights``, after the installed
        events or those given, labeled or as ``encode`` gives them."""
        try:
            self._kernel.infer_goals_into(
                len(self._columns), self._ends, self._targets, self._chances, self._values,
                self._requests if events is None else events if isinstance(events, array) else self.encode(events),
                self._priors, self._sureness, self._along, weights)
        except self._kernel.PlanningError as error:
            raise ValueError(f"invalid goal inference input or no goal supports the evidence: {error}") from error
