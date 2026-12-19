"""Packed numerical observations produced by a native graph."""

from __future__ import annotations

from array import array
from collections.abc import Callable
from typing import TYPE_CHECKING, TypeVar

from nca.episodes import Packed, PreparedGraph
from nca.native import load

if TYPE_CHECKING:
    from nca.native.episodes import PolynomialGrowth


_INVALID_ROW = "native graph must return one complete finite FP64 row per observation"
_Fit = TypeVar("_Fit")


class GraphFloatRows:
    """A typed prepared graph whose declared output uses little-endian FP64 rows.

    The caller selects the wire format for its output type. Its fitted models
    must retain a measurement that implements the same observation semantics.
    """

    def __init__(self, graph: PreparedGraph, *, width: int) -> None:
        if graph.contract is None:
            raise ValueError("a numerical observation graph needs its declared contract")
        if type(width) is not int or not 0 < width <= graph.capacity // 8:
            raise ValueError("each graph output must have space for a complete FP64 row")
        module = load("episodes")
        if module is None or not hasattr(module, "read_f64_observations"):
            raise RuntimeError("graph observations require the native episodes reader")
        self.contract, self.width, self.steps = graph.contract, width, graph.steps
        self._graph, self._module = graph, module
        self._rows = array("d", bytes(8 * graph.steps * width))
        self._view = memoryview(self._rows).toreadonly()
        self._phase = array("q", [0])
        self._grow = self._centered = None
        if type(graph) is PreparedGraph:
            if graph._map_scratch is None and graph._execute is getattr(module, "run_prepared_graph", None):
                self._grow = getattr(module, "grow_polynomial_graph", None)
                self._centered = getattr(module, "fit_centered_graph", None)
            elif graph._map_scratch is not None and graph._execute is getattr(module, "run_graph_maps", None):
                self._grow = getattr(module, "grow_polynomial_mapped_graph", None)
                self._centered = getattr(module, "fit_centered_mapped_graph", None)

    def observe(self, inputs: Packed) -> memoryview:
        """Borrow the complete decoded batch until the next observation."""
        result = self._graph.run(inputs)
        try:
            self._module.read_f64_observations(result.storage, result.lengths, result.capacity,
                                              self.width, self._rows)
        except self._module.EpisodeError as error:
            raise ValueError(_INVALID_ROW) from error
        return self._view

    def _grow_polynomial(self, inputs: Packed, feedback: array | memoryview,
                         degree: int, terms: int, precision: float, tolerance: float) -> PolynomialGrowth | None:
        return self._fit(inputs, feedback, self._grow,
            "polynomial fit requires aligned finite data and a settled, finite solution",
            degree, terms, precision, tolerance)

    def _fit_centered(self, inputs: Packed, feedback: array | memoryview,
                      cutoff: float) -> tuple[float, ...] | None:
        direction = self._fit(inputs, feedback, self._centered,
            "regression fit requires finite observations and a settled, finite solution",
            cutoff)
        return tuple(direction) if direction is not None else None

    def _fit(self, inputs: Packed, feedback: array | memoryview,
             execute: Callable[..., _Fit] | None, invalid_fit: str, *arguments: object) -> _Fit | None:
        # The separate operations also accept custom buffers and aliased borrowed rows.
        if (execute is None or type(inputs) is not Packed
                or type(feedback) is not array or feedback.typecode != "d"
                or feedback is self._rows
                or isinstance(inputs.data, memoryview) and inputs.data.obj is self._rows
                or isinstance(inputs.ends, memoryview) and inputs.ends.obj is self._rows):
            return None
        try:
            return self._graph._execute_through(inputs, execute, self._phase,
                self._graph.capacity, self.width, self._rows, feedback, *arguments)
        except self._module.EpisodeError as error:
            if self._phase[0] == 0:
                raise
            if self._phase[0] == 1:
                raise ValueError(_INVALID_ROW) from error
            raise ValueError(invalid_fit) from error
