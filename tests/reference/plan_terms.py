"""The order of a plan's parts, the inputs it reads and what the slots of a contract call for, written in Python: what the tests
compare with, and what the planners written in Python use."""

from __future__ import annotations

from collections.abc import Iterator, Sequence

from nca.abi import Contract, TypeId
from nca.planner.terms import Apply, Given, Map, Plan


def plan_postorder(plan: Plan) -> Iterator[Plan]:
    """Visit exact plan objects child-first, rejecting a cycle before checking the plan."""
    seen: set[int] = set()
    active: set[int] = set()
    stack = [(plan, False)]
    while stack:
        node, done = stack.pop()
        key = id(node)
        if key in seen:
            continue
        if done:
            active.remove(key)
            seen.add(key)
            yield node
            continue
        if key in active:
            raise ValueError("cyclic explicit plan")
        active.add(key)
        stack.append((node, True))
        if isinstance(node, Apply):
            stack.extend((child, False) for child in reversed(node.args + node.slots))
        elif isinstance(node, Map):
            stack.extend(((node.body, False), (node.source, False)))


def uses(node: Plan, available: Sequence[TypeId]) -> frozenset[int]:
    """The positions of the available inputs ``node`` reads (THEORY §20.8). A
    ``map`` body reads only its element, so a ``map`` uses what its source uses."""
    if isinstance(node, Given):
        position = available.index(node.type_id) if node.position is None else node.position
        return frozenset((position,))
    if isinstance(node, Apply):
        return frozenset().union(*(uses(a, available) for a in node.args))
    return uses(node.source, available)


def slot_goals(contract: Contract) -> list[tuple[tuple[TypeId, ...], TypeId, frozenset[int]]]:
    """Slot goals permit constants and projections, regardless of legacy metadata."""
    return [(inputs, output, frozenset()) for inputs, output in contract.slots]
