"""A plan as the columns that Elisa reads: nodes, links between them, and the experts they apply."""

from __future__ import annotations

from array import array
from collections.abc import Hashable
from typing import Any

from nca.abi import Manifest, Module, TypeId
from nca.planner import Apply, Given, Map, Plan
from nca.planner.terms import plan_postorder
from nca.abi.types import seq_type

_GIVEN, _MAP, _APPLY = 0, 1, 2
_KEPT = 256


class PlanColumns:
    """The nodes of one plan, and those of experts that are plans themselves. Types, nodes and experts are numbers in
    the order they were met. ``plans`` and ``kinds`` give the objects back."""

    def __init__(self, plan: Plan) -> None:
        self.plan = plan
        self.nodes, self.links = array("q"), array("q")
        self.plans: list[Plan] = []
        self.modules: list[Module] = []
        self.manifests: list[Manifest] = []
        self.kinds: list[TypeId] = []
        self.slots: dict[int, tuple[tuple[tuple[TypeId, ...], array[int]], ...]] = {}
        self._types: dict[Hashable, int] = {}
        self._places: dict[int, int] = {}
        self._experts: dict[int, int] = {}
        inside: list[Plan | None] = []
        self.root = self._add(plan, inside)
        ends = array("q")
        for route in inside:  # Grows while routes inside name further experts.
            ends.append(-1 if route is None else self._add(route, inside))
        self.inside = ends

    def kind(self, type_id: TypeId) -> int:
        """The number of a type, or -1 where nothing in the plan has it."""
        return self._types.get(type_id, -1)

    def _type(self, type_id: TypeId) -> int:
        return self._types.setdefault(type_id, len(self._types))

    def _add(self, plan: Plan, inside: list[Plan | None]) -> int:
        for node in plan_postorder(plan):
            if id(node) in self._places:
                continue
            first = len(self.links)
            if isinstance(node, Given):
                position = node.position
                row, output = (0, 0, 0), node.type_id
                kind, detail = _GIVEN, -1 if position is None or position < 0 else position
            elif isinstance(node, Map):
                self.links.extend((self._places[id(node.source)], self._places[id(node.body)]))
                row, output = (first, 2, 0), seq_type(self.kinds[self._places[id(node.body)]])
                kind, detail = _MAP, self._type(node.element)
            else:
                contract = node.contract
                self.links.extend(self._places[id(child)] for child in (*node.args, *node.slots))
                row, output = (first, len(node.args), len(node.slots)), contract.output
                kind, detail = _APPLY, self._expert(node, inside)
                if node.slots:
                    self.slots[len(self.plans)] = tuple(
                        (taken, array("q", map(self._type, taken))) for taken, _ in contract.slots)
            self.nodes.extend((kind, self._type(output), detail, *row))
            self._places[id(node)] = len(self.plans)
            self.plans.append(node)
            self.kinds.append(output)
        return self._places[id(plan)]

    def _expert(self, node: Apply, inside: list[Plan | None]) -> int:
        from nca.runtime import InlineExpert

        module = node.module
        number = self._experts.setdefault(id(module), len(self.modules))
        if number == len(self.modules):
            self.modules.append(module)
            self.manifests.append(module.manifest)
            inside.append(module.route if isinstance(module, InlineExpert) else None)
        return number

    def stands(self) -> bool:
        """Whether every expert still declares what it did when the plan was read."""
        for module, manifest in zip(self.modules, self.manifests):
            now: Any = module.manifest
            if now is not manifest and now != manifest:
                return False
        return True


_COLUMNS: dict[int, PlanColumns] = {}


def columns_of(plan: Plan) -> PlanColumns:
    """The columns of a plan object, kept for the plans that were asked for last."""
    found = _COLUMNS.get(id(plan))
    if found is not None and found.plan is plan and found.stands():
        return found
    found = PlanColumns(plan)
    while len(_COLUMNS) >= _KEPT:
        _COLUMNS.pop(next(iter(_COLUMNS)), None)
    _COLUMNS[id(plan)] = found
    return found
