"""Reusable native batches over installed declaration-ordered planners."""

from __future__ import annotations

import sys
from array import array
from collections.abc import Iterable, Sequence
from functools import partial

from nca import native
from nca.abi import TypeId
from nca.planner.ground import DEFAULT_FRONTIER_BYTES, GroundPlanner
from nca.planner.terms import Plan


class WitnessBatch:
    """Search installed graphs together, decoding only inspected results.

    Request and result buffers use local graph identifiers. Repack after
    changing the library or the order of the installed planners.
    """

    def __init__(self, planners: Sequence[GroundPlanner], *, result_bytes: int = 65536,
                 decision_bytes: int = DEFAULT_FRONTIER_BYTES) -> None:
        if not 0 <= result_bytes <= sys.maxsize or not 0 <= decision_bytes <= sys.maxsize:
            raise ValueError("invalid witness budget")
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("witness batches require native planning")
        self._search = kernel.witnesses
        self._error = kernel.PlanningError
        self._planners = tuple(planners)
        layout, outputs, ends, inputs, generations = (array("q") for _ in range(5))
        given, allowed = bytearray(), bytearray()
        orders, producers, limits, dependencies, installed, origins = (array("q") for _ in range(6))
        supplied = bytearray()
        for planner in self._planners:
            base, targets, boundaries, children, offset = planner._search_columns
            graph = planner._positional
            allowed.extend(bytes(len(base)))
            for vertex in planner._targets.values():
                allowed[len(given) + offset + vertex] = 1
            given.extend(base)
            outputs.extend(targets)
            ends.extend(boundaries)
            inputs.extend(children)
            generations.extend(planner._generations if graph is None else graph.generations)
            limit = planner._depth_limit
            layout.extend((len(given), len(outputs), len(inputs), -1 if limit is None else limit))
            capacity = -1
            if planner._schedule and targets:
                source, rules, stops, ports, ranks, mapping = planner._binding_columns
                supplied.extend(source)
                producers.frombytes(rules.cast("B"))
                limits.frombytes(stops.cast("B"))
                dependencies.frombytes(ports.cast("B"))
                installed.frombytes(ranks.cast("B"))
                origins.frombytes(mapping.cast("B"))
                capacity = planner._order_cells
            orders.extend((len(supplied), len(producers), len(dependencies), len(origins), capacity))
        if producers:
            self._search = partial(kernel.ordered_witnesses, orders, supplied, producers, limits,
                                   dependencies, installed, origins)
        self._columns = layout, allowed, given, outputs, ends, inputs, generations
        self._cells = decision_bytes // 8
        self._result = array("q", [0]) * (result_bytes // 8)
        self._used = -1
        self._count = 0

    def pack(self, queries: Iterable[tuple[int, TypeId, int, bool]]) -> array[int]:
        """Encode (planner index, goal, fuel, stable) requests for refresh."""
        requests = array("q")
        for index, goal, fuel, stable in queries:
            if not 0 <= index < len(self._planners):
                raise IndexError(index)
            planner = self._planners[index]
            planner._check_depth(fuel)
            target = planner._search_columns[4] + planner._targets[goal]
            requests.extend((index, target, fuel, int(stable)))
        return requests

    def refresh(self, requests: array[int], *, fuel: int | None = None) -> None:
        """Replace all results, optionally overriding every request's depth limit.

        Failed searches invalidate earlier results.
        """
        self._used = -1
        if requests.typecode != "q":
            raise ValueError("expected packed signed 64-bit requests")
        depth = -1
        if fuel is not None:
            if fuel < 0:
                raise ValueError("fuel must be nonnegative")
            depth = fuel
        try:
            self._used = self._search(*self._columns, requests, depth, self._cells, self._result)
        except self._error as error:
            if error.code == 4:
                raise MemoryError("witness result, decision or binding budget exceeded") from error
            raise
        self._count = len(requests) // 4

    def snapshot(self) -> bytes:
        """Copy all packed results for comparison within the same installation."""
        if self._used < 0:
            raise RuntimeError("invalid witness batch")
        return bytes(memoryview(self._result)[:self._used])

    def result(self, query: int) -> tuple[int | None, int, Plan] | None:
        """Decode one result. Shallow requests have no prefix, misses return None."""
        if self._used < 0:
            raise RuntimeError("invalid witness batch")
        if not 0 <= query < self._count:
            raise IndexError(query)
        start = self._result[query - 1] if query else self._count
        stop = self._result[query]
        if start + 2 == stop:
            return None
        planner = self._planners[self._result[start]]
        prefix = self._result[start + 1]
        records = self._result[start + 2:stop].tolist()
        (node, route), = planner._materialize(records, planner._positional)
        return None if prefix < 0 else prefix, node // len(planner._search_columns[0]) + 1, route
