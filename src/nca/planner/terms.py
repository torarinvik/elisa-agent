"""Typed plan terms and structural input/output inspection."""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import cached_property
from typing import Any, Union

from nca import native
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

    @cached_property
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


def _parts(node: Plan) -> tuple[Plan, ...]:
    if isinstance(node, Apply):
        return node.args + node.slots
    return (node.source, node.body) if isinstance(node, Map) else ()


def _read_parts(node: Plan) -> tuple[Plan, ...]:
    """The parts that read what their plan is given. The body of a map reads its element alone, and the plan of a slot what the
    slot takes."""
    if isinstance(node, Apply):
        return node.args
    return (node.source,) if isinstance(node, Map) else ()


def walked(plan: Any, parts: Callable[[Any], tuple[Any, ...]]) -> list[Any]:
    """A plan and what it is made of, told apart as objects, each once and after its own parts. A cycle is refused."""
    order: list[Any] = []
    caller = parts, lambda node, _: order.append(node), (ValueError, "cyclic explicit plan")
    native.required("graphs").keep_graph(caller, (plan,), [], {}, {}, [])
    return order


def plan_postorder(plan: Plan) -> list[Plan]:
    """The nodes of a plan, told apart as objects, each once and after its parts. A cycle is refused."""
    return walked(plan, _parts)


def uses(node: Plan, available: Sequence[TypeId]) -> frozenset[int]:
    """The positions of the available inputs ``node`` reads (THEORY §20.8). A
    ``map`` body reads only its element, so a ``map`` uses what its source uses."""
    return frozenset(available.index(part.type_id) if part.position is None else part.position
                     for part in walked(node, _read_parts) if isinstance(part, Given))


def output_type(node: Plan) -> TypeId:
    if isinstance(node, Given):
        return node.type_id
    if isinstance(node, Apply):
        return node.contract.output
    return seq_type(output_type(node.body))


def slot_goals(contract: Contract) -> list[tuple[tuple[TypeId, ...], TypeId, frozenset[int]]]:
    """What the plan of each slot is given and makes, and which inputs it must read: none, so constants and projections count."""
    return [(inputs, output, frozenset()) for inputs, output in contract.slots]
