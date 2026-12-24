"""Registration boundary for repeated additive charges on a fixed route graph."""

from __future__ import annotations

from array import array
from collections.abc import Mapping, Sequence
from typing import Any

from nca import native
from nca.abi import NOTHING, Demand, Module, SequenceDemand, elem_type, seq_type
from nca.effects import effect_call
from nca.packages import Export, Requirement, Upcast
from nca.planner import Apply, Given, Map, Plan, output_type


def _decided(module: Any, place: int, demand: Demand) -> Demand:
    """What an answer of ``module`` depends on in one input: all of it, where the expert has no rule."""
    rule = getattr(module, "decides", None) or getattr(module, "demand", None)
    return None if rule is None else effect_call(module.manifest.effects, rule, place, demand)


def _element(demand: Demand, place: int, length: int) -> Demand:
    return demand.element(place, length) if isinstance(demand, SequenceDemand) else demand


def _identity(module: Any) -> str | None:
    return getattr(module, "identity", None)


def _given_place(given: Given, owner: Apply, slot: int) -> int | None:
    """Which input a given value is: of a package, or of what fills a slot."""
    if given.position is not None:
        return given.position
    types = owner.module.manifest.contract.inputs if slot < 0 else owner.contract.slots[slot][0]
    return types.index(given.type_id) if given.type_id in types else None


def _slot_place(requirement: Apply, package: Apply) -> int | None:
    slots = getattr(package.module, "requirements", ())
    return next((place for place, slot in enumerate(slots) if slot is requirement.module), None)


ROUTES = (Given, Apply, Map, Export, Upcast, Requirement, (ValueError, "cyclic route or package export"), _identity,
          output_type, elem_type, seq_type, _given_place, _slot_place,
          (ValueError, "a rate, a length or a level is out of range"), None, NOTHING, _decided, _element)
"""What the kernel needs to know of routes and of experts, as ``RouteHeld`` and ``ChargeHeld`` say."""


class RiskProgram:
    """Snapshot a family of routes for native, length-dependent risk evaluation.

    Columns follow the first occurrence of each primitive identity. Missing
    evidence is encoded as -1. Shared subplans are evaluated once but charged
    for every occurrence. Rebuild after changing routes or call declarations.
    """

    def __init__(self, routes: Sequence[Plan]) -> None:
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("route charges require the native planning extension")
        self._evaluate = kernel.route_bounds
        self._counts = kernel.route_counts
        experts: list[Module] = []
        columns: dict[str, int] = {}
        table = native.required("judging").route_tables(ROUTES, list(routes), experts, columns)
        self.identities: tuple[str, ...] = tuple(columns)
        self._graph = (len(columns), *(array("q", table[name]) for name in ("sources", "splits", "ends", "inputs")),
                       *(array("d", table[name]) for name in ("fixed", "per_element")), array("q", table["roots"]))
        self._size = len(table["roots"])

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
        written = self._evaluate(*self._graph, lengths, bounds, out)
        if written != size:
            raise RuntimeError("incomplete native route charges")
        return out

    def counts(self, length: int) -> array[float]:
        """One route's invocation weights, in identity order."""
        if self._size != 1:
            raise ValueError("counts requires one route")
        out = array("d", [0.]) * len(self.identities)
        self._counts(*self._graph, length, out)
        return out


def audit_levels(beta: float, counts: Sequence[float]) -> array[float]:
    """Conservative proportional shares for §31.5. Zero counts spend nothing."""
    levels = array("d", counts)
    kernel = native.required("planning")
    try:
        kernel.audit_levels(beta, levels)
    except kernel.PlanningError as exc:
        raise ValueError("invalid audit budget, count or allocation underflow") from exc
    return levels
