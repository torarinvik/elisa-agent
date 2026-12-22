"""Packed input-position states for declaration-ordered search."""

from __future__ import annotations

from array import array
from dataclasses import dataclass
from types import ModuleType


@dataclass(slots=True)
class PositionGraph:
    """Columns that Elisa owns, read in place."""

    vertices: memoryview
    given: memoryview
    positions: memoryview
    outputs: memoryview
    origins: memoryview
    ends: memoryview
    inputs: memoryview
    generations: memoryview

    @classmethod
    def install(cls, kernel: ModuleType, width: int, limits: array[int], supplied: array[int],
                required: frozenset[int], budget: int,
                outputs: array[int] | memoryview, splits: array[int],
                ends: array[int] | memoryview, inputs: array[int] | memoryview,
                generations: array[int], rules: int, patterns: bytes) -> PositionGraph:
        """The graph of the first `rules` rules, in at most `budget` bytes while it is built. Scope s supplies the
        absolute vertices `supplied[limits[s - 1]:limits[s]]`."""
        ports = ends[rules - 1] if rules else 0
        try:
            table = kernel.position_table(
                width, limits, supplied, sorted(required), memoryview(outputs)[:rules],
                memoryview(splits)[:rules], memoryview(ends)[:rules], memoryview(inputs)[:ports],
                memoryview(generations)[:rules], patterns, budget)
        except kernel.PlanningError as error:
            if error.code == 4:
                raise MemoryError("position graph exceeds max_expansion_bytes") from error
            raise
        return cls(kernel.position_vertices(table), kernel.position_given(table), kernel.position_positions(table),
                   kernel.position_outputs(table), kernel.position_origins(table), kernel.position_ends(table),
                   kernel.position_inputs(table), kernel.position_generations(table))
