"""Typed plan terms and structural input/output inspection."""
from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from typing import Union

from nca.abi import Binding, Contract, Module, TypeId, seq_type


class UnsupportedContract(ValueError):
    """What the planner has no way to do."""


@dataclass(frozen=True)
class Given:
    """An available input: the one at ``position`` among the available types,
    or the first of type ``type_id`` when ``position`` is ``None``."""

    type_id: TypeId
    position: int | None = None


@dataclass(frozen=True)
class Apply:
    module: Module
    args: tuple["Plan", ...]
    slots: tuple["Plan", ...] = ()
    """One plan per slot of the module's contract, each from the slot's inputs."""
    binding: Binding = ()
    """The instance of a polymorphic contract that is applied (THEORY §2.1)."""

    @property
    def contract(self) -> Contract:
        """The applied instance of the module's contract."""
        return self.module.manifest.contract.instance(self.binding)


@dataclass(frozen=True)
class Map:
    """Run ``body`` on each element (of type ``element``) of ``source``."""

    element: TypeId
    body: "Plan"
    source: "Plan"


Plan = Union[Given, Apply, Map]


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


def output_type(node: Plan) -> TypeId:
    if isinstance(node, Given):
        return node.type_id
    if isinstance(node, Apply):
        return node.contract.output
    return seq_type(output_type(node.body))
