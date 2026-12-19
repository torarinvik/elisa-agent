"""Encode the exact applications and inputs of a plan for GraphTape."""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from typing import TYPE_CHECKING

from nca.abi import TypeId
from nca.planner.terms import Apply, Given, Plan

if TYPE_CHECKING:
    from nca.planner.specialize import MapPlanner


def explicit_graph_witness(planner: MapPlanner, inputs: tuple[TypeId, ...], nodes: Sequence[Plan]) -> array[int]:
    """Encode child-first nodes and preserve each argument occurrence."""
    indices = {id(module): index for index, module in enumerate(planner._modules)}
    if len(indices) != len(planner._modules):
        raise ValueError("a plan's exact module must have one native implementation")
    encoded: array[int] = array("q")
    ordinals: dict[int, int] = {}
    for ordinal, node in enumerate(nodes):
        if isinstance(node, Given):
            if node.type_id not in inputs or (node.position is not None and
                    not (0 <= node.position < len(inputs) and inputs[node.position] == node.type_id)):
                raise ValueError("given does not name a graph input")
            terms = planner.type_tokens(node.type_id)
            encoded.extend((-1, 0, len(terms)))
            encoded.extend(terms)
        elif isinstance(node, Apply) and not node.slots and not node.module.manifest.contract.slots:
            origin = indices.get(id(node.module))
            if origin is None:
                raise ValueError("graph does not have the plan's exact expert")
            names = planner._names[origin]
            binding = dict(node.binding)
            if len(node.binding) != len(names) or binding.keys() != set(names):
                raise ValueError("plan binding does not match its native expert contract")
            encoded.extend((origin, len(node.args)))
            for name in names:
                terms = planner.ground_tokens(binding[name])
                encoded.append(len(terms))
                encoded.extend(terms)
            encoded.extend(ordinals[id(child)] for child in node.args)
        else:
            raise ValueError("explicit graph tapes require given inputs and applications without slots or maps")
        ordinals[id(node)] = ordinal
    return encoded
