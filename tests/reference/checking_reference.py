"""What type a plan makes as Python worked it out, by which the kernel's check is tested (``NCA.infer``)."""

from __future__ import annotations

from collections.abc import Sequence

from nca.abi import Module, TypeId, canonical_type, seq_type, variables_of
from nca.planner.terms import Apply, Given, Plan
from reference.plan_terms import slot_goals, uses


def infer(modules: Sequence[Module], available: Sequence[TypeId], node: Plan) -> TypeId | None:
    """The type ``node`` produces, or ``None`` if it is not well-typed."""
    if isinstance(node, Given):
        if node.position is None:
            return node.type_id if node.type_id in available else None
        in_range = 0 <= node.position < len(available)
        return node.type_id if in_range and available[node.position] == node.type_id else None
    if isinstance(node, Apply):
        if not any(m is node.module for m in modules) or not _instantiates(node):
            return None
        contract = node.contract
        arg_types = [infer(modules, available, arg) for arg in node.args]
        if len(node.slots) != len(contract.slots) or any(
            infer(modules, inputs, filling) != output or not required <= uses(filling, inputs)
            for filling, (inputs, output, required) in zip(node.slots, slot_goals(contract))
        ):
            return None
        return contract.output if tuple(arg_types) == contract.inputs else None
    body = infer(modules, (node.element,), node.body)
    source = infer(modules, available, node.source)
    if body is None or source != seq_type(node.element):
        return None
    return seq_type(body)


def _instantiates(node: Apply) -> bool:
    """Whether ``node.binding`` binds exactly the variables of the module's
    contract, free ones included, each to a ground type in canonical form."""
    names = [name for name, _ in node.binding]
    if frozenset(names) != node.module.manifest.contract.variables or len(names) != len(set(names)):
        return False
    try:
        return all(
            canonical_type(t) == t and not variables_of(t) for _, t in node.binding
        )
    except ValueError:
        return False
