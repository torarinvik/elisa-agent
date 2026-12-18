"""Encode the exact applications and inputs of a plan for GraphTape."""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from typing import TYPE_CHECKING, NamedTuple

from nca.abi import TypeId
from nca.planner.terms import Apply, Given, Plan

if TYPE_CHECKING:
    from nca.planner.specialize import MapPlanner


class _Node(NamedTuple):
    ordinal: int
    applications: int
    cells: int
    price: int


def explicit_graph_witness(planner: MapPlanner, inputs: tuple[TypeId, ...], prices: Sequence[int], plan: Plan, *,
                           budget: int, tape_cells: int) -> tuple[array[int], int]:
    """Encode in child-first order and bound the expanded tape, including shared occurrences."""
    from nca.runtime import BudgetExceeded

    indices = {id(module): index for index, module in enumerate(planner._modules)}
    if len(indices) != len(planner._modules):
        raise ValueError("a plan's exact module must have one native implementation")
    encoded: array[int] = array("q")
    nodes: dict[int, _Node] = {}
    active: set[int] = set()
    pending = [(plan, False)]
    while pending:
        node, visited = pending.pop()
        key = id(node)
        if key in nodes:
            continue
        if isinstance(node, Given):
            if node.type_id not in inputs or (node.position is not None and
                    not (0 <= node.position < len(inputs) and inputs[node.position] == node.type_id)):
                raise ValueError("given does not name a graph input")
            terms = planner.type_tokens(node.type_id)
            encoded.extend((-1, 0, len(terms)))
            encoded.extend(terms)
            applications, cells, price = 0, 1, 0
        elif not isinstance(node, Apply) or node.slots or node.contract.slots:
            raise ValueError("explicit graph tapes require given inputs and applications without slots or maps")
        elif not visited:
            if key in active:
                raise ValueError("cyclic explicit graph")
            active.add(key)
            pending.append((node, True))
            pending.extend((child, False) for child in reversed(node.args))
            continue
        else:
            active.remove(key)
            origin = indices.get(id(node.module))
            if origin is None:
                raise ValueError("graph does not have the plan's exact expert")
            names = planner._names[origin]
            binding = dict(node.binding)
            if len(node.binding) != len(names) or binding.keys() != set(names):
                raise ValueError("plan binding does not match its native expert contract")
            children = [nodes[id(child)] for child in node.args]
            applications = 1 + sum(child.applications for child in children)
            cells = 1 + sum(child.cells for child in children)
            price = prices[origin] + sum(child.price for child in children)
            encoded.extend((origin, len(children)))
            for name in names:
                terms = planner.ground_tokens(binding[name])
                encoded.append(len(terms))
                encoded.extend(terms)
            encoded.extend(child.ordinal for child in children)
        if applications > budget:
            raise BudgetExceeded(f"budget of {budget} invocations exhausted")
        if cells > tape_cells or price >= 1 << 63:
            raise ValueError("explicit graph exceeds its native tape or price limit")
        nodes[key] = _Node(len(nodes), applications, cells, price)
    return encoded, nodes[id(plan)].price
