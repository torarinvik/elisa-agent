"""Install finite stationary callback models for native goal inference and inverse planning (§92)."""

from __future__ import annotations

from array import array
from collections import deque
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from functools import cached_property
from typing import Generic, TypeVar

from nca import native
from nca.planner.agency import Model, _TransitionBuffers

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
G = TypeVar("G", bound=Hashable)


@dataclass
class _TransitionRows(_TransitionBuffers, Generic[S]):
    ids: dict[S, int]
    reached: set[S]

    def complete(self, width: int) -> None:
        """Add empty rows for states reached only at depth zero."""
        terminal = max(1, len(self.ids)) * width - len(self.ends)
        self.ends.extend(array("q", [len(self.targets)]) * terminal)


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
            layers = [[query[0]]]
        else:
            layers = []
            if kernel.install_paths(paths, layers, boundaries) < 0:
                raise ValueError("a path has one state more than it has moves")
        graph = _TransitionRows[S](array("q"), array("q"), array("d"), {}, set())
        depths = array("q", [horizon]) if query is not None else array("q")
        if not kernel.discover_transitions(tuple(layers), depths, tuple(columns), model,
                                           graph.ids, graph.reached, graph.publish):
            raise ValueError("invalid transition row")
        graph.complete(self._actions)
        self._targets, self._chances, self._ends = graph.targets, graph.chances, graph.ends
        self._root = graph.ids[query[0]] if query else -1
        self._features = self._initial * len(graph.ids) if graph.ids else self._initial
        if graph.ids and not kernel.inverse_features(graph.ids, graph.reached, features, width, self._features):
            raise ValueError("feature width must match the weight vector")
        self._ids = graph.ids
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
        if not self._kernel.encode_paths(paths, self._ids, self._columns, len(self._columns), choices, boundaries):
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


def _check_packed_view(events: memoryview) -> None:
    if events.ndim != 1 or not events.c_contiguous or events.itemsize != 8 or events.format not in ("q", "l"):
        raise TypeError("packed input must be a contiguous signed 64-bit vector")


def _double_view(buffer: memoryview) -> bool:
    return buffer.ndim == 1 and buffer.c_contiguous and buffer.itemsize == 8 and buffer.format == "d"


def _require_writable_goal_view(buffer: memoryview) -> None:
    if buffer.readonly or not _double_view(buffer):
        raise TypeError("output must be a writable contiguous vector of doubles")


class GoalBatch(Generic[G, S, A]):
    """An installed stationary model and the moves observed under it (§92.1)."""

    def __init__(self, goals: Mapping[G, float], actions: Sequence[A], model: Model[S, A],
                 value: Callable[[G, S], float], events: Sequence[tuple[S, A, int]],
                 sureness: float, along: bool) -> None:
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("batch goal inference requires the native planning extension")
        self._kernel = kernel
        records = tuple(events)
        self._keys = tuple(goals)
        self._priors = array("d", goals.values())
        self._sureness, self._along = sureness, along
        self._columns = {action: i for i, action in enumerate(dict.fromkeys(actions))}
        graph = _TransitionRows[S](array("q"), array("q"), array("d"), {}, set())
        try:
            valid = kernel.discover_observations(records, len(records), tuple(self._columns), model,
                                                 graph.ids, graph.reached, graph.publish)
        except kernel.PlanningError as error:
            raise ValueError("invalid transition row") from error
        if not valid:
            raise ValueError("a move needs a state, action and at least one step left")
        graph.complete(len(self._columns))
        self._targets, self._chances, self._ends = graph.targets, graph.chances, graph.ends
        self._values = array("d", [0.]) * (max(1, len(graph.ids)) * len(self._keys))
        if graph.ids and not kernel.goal_values(tuple(graph.ids), self._keys, graph.reached,
                                               self._priors, value, self._values):
            raise ValueError("invalid goal valuation dimensions")
        self._ids = graph.ids
        self._requests = self.encode(records)

    @cached_property
    def _idle(self) -> deque[array[int]]:
        """At most one idle buffer, allocated only for changing observations."""
        return deque(maxlen=1)

    def encode(self, events: Sequence[tuple[S, A, int]]) -> array[int]:
        """The events as the native filter reads them, for a caller that receives the same moves again or whose
        source gives them already encoded."""
        return self._encode(events, None)

    def _encode(self, events: Sequence[tuple[S, A, int]], requests: array[int] | None) -> array[int]:
        records = events if isinstance(events, (list, tuple)) else tuple(events)
        size = 2 * len(records)
        if requests is None or len(requests) != size:
            requests = array("q", [0]) * size
        if not self._kernel.encode_observations(records, self._ids, self._columns, len(self._columns), requests):
            raise ValueError("each observation needs a state, action and remaining horizon")
        return requests

    def encode_queries(self, queries: Iterable[tuple[S, int]]) -> array[int]:
        """Pack (state, remaining horizon) pairs for this installed model."""
        if type(queries) is list or type(queries) is tuple:
            result = array("q", [0]) * (2 * len(queries))
            if not self._kernel.encode_queries(queries, self._ids, result):
                raise ValueError("each query needs an installed state and a positive horizon")
            return result
        # A producer may reuse its row or require validation before advancing.
        result = array("q")
        for state, left in queries:
            if state not in self._ids or left < 1:
                raise ValueError("each query needs an installed state and a positive horizon")
            result.append(self._ids[state])
            result.append(left)
        return result

    def expected_into(self, probabilities: array[float] | memoryview, queries: array[int] | memoryview,
                      weights: array[float] | memoryview) -> None:
        """Predict moves for each packed query from one set of goal weights.

        Supply weights in the same order as posterior_into. The output has one
        row per query, in first-occurrence action order. Queries are independent
        and must stay inside the installed transition graph.
        """
        if isinstance(queries, memoryview):
            _check_packed_view(queries)
        elif not isinstance(queries, array) or queries.typecode != "q":
            raise TypeError("queries must be signed 64-bit pairs from encode_queries")
        doubles = (_double_view(weights) if isinstance(weights, memoryview)
                   else isinstance(weights, array) and weights.typecode == "d")
        if not doubles or len(weights) != len(self._keys):
            raise ValueError("expected one double per installed goal")
        if isinstance(probabilities, memoryview):
            _require_writable_goal_view(probabilities)
        elif not isinstance(probabilities, array) or probabilities.typecode != "d":
            raise TypeError("probabilities must be an array of doubles")
        try:
            self._kernel.expected_moves(len(self._columns), self._ends, self._targets, self._chances,
                                        self._values, queries, self._priors, weights, self._sureness, self._along, probabilities)
        except self._kernel.PlanningError as error:
            raise ValueError(f"invalid goal prediction input: {error}") from error

    def posterior(self, events: Sequence[tuple[S, A, int]] | array[int] | memoryview | None = None) -> dict[G, float]:
        """Weigh the initial goals after all events, with one native call."""
        weights = array("d", bytes(8 * len(self._keys)))
        self.posterior_into(weights, events)
        return dict(zip(self._keys, weights, strict=True))

    @cached_property
    def _integer_labels(self) -> tuple[array[int], array[int]]:
        def labels(keys: Iterable[Hashable]) -> array[int]:
            result = array("q")
            for key in keys:
                if type(key) is not int:
                    raise TypeError("native label streams require integer states and actions")
                result.append(key)
            return result

        return labels(self._ids), labels(self._columns)

    def posterior_labels_into(self, weights: array[float] | memoryview, events: array[int] | memoryview) -> None:
        """Filter consecutive (state, action, horizon) triples of signed 64-bit integers.

        State and action labels are the original integers supplied to the model.
        The stream can change every batch without conversion to Python tuples.
        """
        if isinstance(events, memoryview):
            _check_packed_view(events)
        if isinstance(weights, memoryview):
            _require_writable_goal_view(weights)
        states, actions = self._integer_labels
        if not states and not events:
            self.posterior_into(weights)
            return
        try:
            self._kernel.infer_labeled_goals_into(
                states, actions, self._ends, self._targets, self._chances, self._values,
                events, self._priors, self._sureness, self._along, weights)
        except self._kernel.PlanningError as error:
            raise ValueError(f"invalid labeled evidence or unsupported goal: {error}") from error

    def posterior_into(self, weights: array[float] | memoryview,
                       events: Sequence[tuple[S, A, int]] | array[int] | memoryview | None = None) -> None:
        """Write the goals' posterior weights, in the order of the goals given, into ``weights``, after the installed
        events or those given. Packed pairs from ``encode`` can also arrive in a
        contiguous signed 64-bit memoryview."""
        if isinstance(weights, memoryview):
            _require_writable_goal_view(weights)
        if events is None or isinstance(events, array):
            self._infer(weights, self._requests if events is None else events)
            return
        if isinstance(events, memoryview):
            _check_packed_view(events)
            self._infer(weights, events)
            return
        # Label hashing may re-enter inference. Take exclusive use until the native call returns.
        try:
            idle = self._idle.pop()
        except IndexError:
            idle = None
        requests = self._encode(events, idle)
        try:
            self._infer(weights, requests)
        finally:
            self._idle.append(requests)

    def _infer(self, weights: array[float] | memoryview, requests: array[int] | memoryview) -> None:
        try:
            self._kernel.infer_goals_into(
                len(self._columns), self._ends, self._targets, self._chances, self._values,
                requests, self._priors, self._sureness, self._along, weights)
        except self._kernel.PlanningError as error:
            raise ValueError(f"invalid goal inference input or no goal supports the evidence: {error}") from error
