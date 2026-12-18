"""Packed numerical observations produced by a native graph."""

from array import array

from nca.episodes import Packed, PreparedGraph
from nca.native import load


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

    def observe(self, inputs: Packed) -> memoryview:
        """Borrow the complete decoded batch until the next observation."""
        result = self._graph.run(inputs)
        try:
            self._module.read_f64_observations(result.storage, result.lengths, result.capacity,
                                              self.width, self._rows)
        except self._module.EpisodeError as error:
            raise ValueError("native graph must return one complete finite FP64 row per observation") from error
        return self._view
