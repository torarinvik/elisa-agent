"""What the route of a package costs and how often it calls the package's slots, counted by walking the route in Python."""

from __future__ import annotations

from collections.abc import Callable, Sequence

from nca.abi import Calls, Module
from nca.optimize import slot_calls
from nca.packages import Requirement
from nca.planner import Given, Map, Plan


def charge(node: Plan, length: int, unit: Callable[[Module], float]) -> float:
    if isinstance(node, Given):
        return 0.0
    if isinstance(node, Map):
        return charge(node.source, length, unit) + length * charge(node.body, length, unit)
    calls = slot_calls(node.module.manifest, length) or [1.0] * len(node.slots)
    return (unit(node.module) + sum(charge(arg, length, unit) for arg in node.args)
            + sum(n * charge(sub, length, unit) for n, sub in zip(calls, node.slots, strict=True)))


def package_charge(route: Plan, length: int, requirements: Sequence[Requirement]) -> tuple[float, tuple[Calls, ...]]:
    calls: list[Calls] = []
    for requirement in requirements:
        none, one, two = (charge(route, at, lambda module, slot=requirement: float(module is slot)) for at in range(3))
        if two - one != one - none:
            calls.clear()
            break
        calls.append(Calls(none, one - none))
    return charge(route, length, lambda module: module.manifest.cost), tuple(calls)
