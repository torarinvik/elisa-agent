"""Registration boundary for repeated additive charges on a fixed route graph."""

from __future__ import annotations

import math
import sys
from array import array
from collections.abc import Mapping, Sequence
from typing import Any

from nca import native
from nca.abi import Calls, Module
from nca.packages import Export, Requirement, Upcast
from nca.planner import Apply, Map, Plan


class RiskProgram:
    """Snapshot a family of routes for native, length-dependent risk evaluation.

    Columns follow the first occurrence of each primitive identity. Missing
    evidence is encoded as -1. Shared subplans are evaluated once but charged
    for every occurrence. Rebuild after changing routes or call declarations.
    """

    def __init__(self, routes: Sequence[Plan], *, by_module: bool = False) -> None:
        """With ``by_module``, every expert object has a column of its own, whether it has an identity or not:
        ``modules`` has them in that order."""
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("route charges require the native planning extension")
        self._evaluate = kernel.route_bounds
        self._counts = kernel.route_counts
        sources, splits, ends, inputs = (array("q") for _ in range(4))
        fixed, rates = array("d"), array("d")
        roots = array("q")
        columns: dict[str | int, int] = {}
        modules: list[Module] = []
        indices: dict[int, int] = {}
        visiting: set[int] = set()

        def add(child: Plan, calls: Calls) -> None:
            inputs.append(indices[id(child)])
            fixed.append(calls.fixed)
            rates.append(calls.per_element)

        ordinary = Calls()
        per_element = Calls(per_element=1.)
        for root in routes:
            stack = [(root, False)]
            while stack:
                node, ready = stack.pop()
                key = id(node)
                if key in indices:
                    continue
                if not ready:
                    if key in visiting:
                        raise ValueError("cyclic route or package export")
                    visiting.add(key)
                    stack.append((node, True))
                    if isinstance(node, Map):
                        stack.extend(((node.body, False), (node.source, False)))
                    elif isinstance(node, Apply):
                        stack.extend((child, False) for child in reversed(node.slots))
                        stack.extend((child, False) for child in reversed(node.args))
                        module = node.module
                        if isinstance(module, Export):
                            stack.append((module.route, False))
                        elif not isinstance(module, (Requirement, Upcast)):
                            identity = id(module) if by_module else getattr(module, "identity", None)
                            if identity is not None and columns.setdefault(identity, len(columns)) == len(modules):
                                modules.append(module)
                    continue

                visiting.remove(key)
                indices[key] = len(sources)
                source = -1  # structural node
                if isinstance(node, Apply):
                    module = node.module
                    if isinstance(module, Export):
                        source = indices[id(module.route)]
                    elif not isinstance(module, (Requirement, Upcast)):
                        identity = id(module) if by_module else getattr(module, "identity", None)
                        source = -2 if identity is None else -3 - columns[identity]
                    calls = module.manifest.calls
                    if node.slots and len(calls) != len(node.slots):
                        source = -2  # unknown multiplicity
                    else:
                        for slot, count in zip(node.slots, calls):
                            add(slot, count)
                elif isinstance(node, Map):
                    add(node.body, per_element)
                splits.append(len(inputs))
                if isinstance(node, Apply):
                    for arg in node.args:
                        add(arg, ordinary)
                elif isinstance(node, Map):
                    add(node.source, ordinary)
                sources.append(source)
                ends.append(len(inputs))
            roots.append(indices[id(root)])
        self.identities: tuple[Any, ...] = tuple(columns)
        self.modules = tuple(modules)
        self._graph = (len(columns), sources, splits, ends, inputs, fixed, rates, roots)
        self._size = len(roots)

    @classmethod
    def for_modules(cls, modules: Sequence[Module]) -> RiskProgram:
        """Compute direct rates for planner.risk_modules, excluding outer fillings."""
        return cls([Apply(module, ()) for module in modules])

    def pack(self, bounds: Mapping[str, float]) -> array[float]:
        """Encode one identity mapping. Omitted bounds remain unknown."""
        return array("d", (bounds.get(identity, -1.) for identity in self.identities))

    def evaluate(self, lengths: Sequence[int], bounds: Sequence[float], *,
                 out: array[float] | None = None) -> array[float]:
        """Apply one shared row or one row per length. Return request-major charges.

        Use a disjoint double buffer for out. Discard its contents on error.
        """
        size = len(lengths) * self._size
        if out is None:
            out = array("d", [0.]) * size
        if out is bounds or out is lengths:
            raise ValueError("output must be disjoint from inputs")
        written = self._evaluate(*self._graph, lengths, bounds, sys.version_info >= (3, 12), out)
        if written != size:
            raise RuntimeError("incomplete native route charges")
        return out

    def counts(self, length: int) -> array[float]:
        """One route's invocation weights, in identity order."""
        if self._size != 1:
            raise ValueError("counts requires one route")
        out = array("d", [0.]) * len(self.identities)
        self._counts(*self._graph, length, sys.version_info >= (3, 12), out)
        return out


def audit_levels(beta: float, counts: Sequence[float]) -> array[float]:
    """Conservative proportional shares for §31.5. Zero counts spend nothing."""
    levels = array("d", counts)
    kernel = native.load("planning")
    if kernel is not None:
        try:
            kernel.audit_levels(beta, levels)
        except kernel.PlanningError as exc:
            raise ValueError("invalid audit budget, count or allocation underflow") from exc
        return levels

    if not 0 < beta < 1 or any(not math.isfinite(w) or w < 0 for w in levels):
        raise ValueError("invalid audit budget or count")
    largest = max(levels, default=0.)
    active = sum(w > 0 for w in levels)
    if active == 0:
        return levels
    denominator = 0.
    for w in levels:
        if w:
            upper = 1. if w == largest else math.nextafter(w / largest, 2.)
            denominator = math.nextafter(denominator + upper, math.inf)
    for i, w in enumerate(levels):
        if w:
            lower = 1. if w == largest else math.nextafter(w / largest, 0.)
            fraction = math.nextafter(lower / denominator, 0.)
            levels[i] = beta if active == 1 else math.nextafter(fraction * beta, 0.)
            if not levels[i]:
                raise ValueError("audit allocation underflow")
    return levels
