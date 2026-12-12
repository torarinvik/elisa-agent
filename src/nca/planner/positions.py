"""Packed input-position states for declaration-ordered search."""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from dataclasses import dataclass
from types import ModuleType


@dataclass(slots=True)
class PositionGraph:
    vertices: array[int]
    given: bytearray
    positions: array[int]
    outputs: array[int]
    origins: array[int]
    ends: array[int]
    inputs: array[int]
    generations: array[int]

    @classmethod
    def install(cls, kernel: ModuleType, width: int, scopes: Sequence[tuple[str, ...]],
                names: tuple[str, ...], required: frozenset[int], budget: int,
                outputs: array[int], splits: array[int], ends: array[int], inputs: array[int],
                generations: array[int], rules: int, patterns: bytes) -> PositionGraph:
        """Retain only populated columns after native graph discovery."""
        ids = {name: i for i, name in enumerate(names)}
        limits, supplied = array("q"), array("q")
        for i, scope in enumerate(scopes):
            supplied.extend(i * width + ids[name] for name in scope)
            limits.append(len(supplied))
        ports = ends[rules - 1] if rules else 0
        source = (width, limits, supplied, sorted(required), memoryview(outputs)[:rules],
                  memoryview(splits)[:rules], memoryview(ends)[:rules], memoryview(inputs)[:ports])
        # Eight signed integer columns (including temporary claims) and one byte.
        maximum = budget // 65
        capacity = min(maximum, max(64, width, ports))
        while True:
            given = bytearray(capacity)
            vertices, positions, targets, origins, boundaries, children, claims, installed = (
                array("q", [0]) * capacity for _ in range(8))
            try:
                used = kernel.positional(*source, vertices, given, positions, targets, origins,
                                         boundaries, children, claims, memoryview(generations)[:rules],
                                         installed, patterns)
            except kernel.PlanningError as error:
                if error.code != 4:
                    raise
                if capacity == maximum:
                    raise MemoryError("position graph exceeds max_expansion_bytes") from error
                capacity = min(maximum, capacity * 2)
            else:
                break
        del given[used["vertices"]:]
        for column in (vertices, positions):
            del column[used["vertices"]:]
        for column in (targets, origins, boundaries, installed):
            del column[used["rules"]:]
        del children[used["ports"]:]
        return cls(vertices, given, positions, targets, origins, boundaries, children, installed)
