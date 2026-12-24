"""What installed signatures can be asked, and calls of a named expert, as Python found them, by which the kernel is tested."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from itertools import chain

from nca.abi import Binding, Contract, Message, Module, Request, match_type, substitute, type_parts, variables_of
from nca.planner.requests import RequestCandidate, RequestTemplates
from nca.planner.terms import Apply, Given, Plan
from reference.index_reference import ProducerIndex
from reference.planning_reference import plan_stable


def candidates(templates: RequestTemplates, messages: Sequence[Message], work: int | None) -> Iterator[RequestCandidate]:
    remaining = None if work is None else iter(range(work))
    if variables_of(*(message.type_id for message in messages)):
        raise ValueError("request evidence must have ground types")
    groups: dict[str | None, list[Contract]] = {}
    for module in templates._firsts:
        contract = module.manifest.contract
        head = _head(contract.inputs[0]) if contract.inputs else ""
        groups.setdefault(head, []).append(contract)
    heads = dict.fromkeys(("", *(_head(message.type_id) for message in messages), None)) if messages else ("",)
    for contract in chain.from_iterable(groups.get(head, ()) for head in heads):
        if remaining is not None and next(remaining, None) is None:
            return
        for request in _bindings(contract, messages, remaining):
            yield RequestCandidate(request, templates._providers[contract.inputs, contract.output])


def _head(type_id: str) -> str | None:
    """A type's constructor, or ``None`` for a variable."""
    return None if type_id.startswith("?") else type_parts(type_id)[0]


def _bindings(contract: Contract, messages: Sequence[Message], remaining: Iterator[int] | None) -> Iterator[Request]:
    inputs: list[tuple[str, object]] = []

    def visit(position: int, binding: Binding) -> Iterator[Request]:
        if position == len(contract.inputs):
            result, = substitute((contract.output,), binding)
            if not variables_of(result):
                yield Request(result, tuple(inputs))
            return
        for message in messages:
            if remaining is not None and next(remaining, None) is None:
                return
            extended = match_type(contract.inputs[position], message.type_id, binding)
            if extended is not None:
                inputs.append((message.type_id, message.payload))
                yield from visit(position + 1, extended)
                inputs.pop()

    yield from visit(0, ())


def bound_route(module: Module, inputs: tuple[str, ...], output: str, index: ProducerIndex | None,
                fuel: int) -> Plan | None:
    contract = module.manifest.contract
    if len(inputs) != len(contract.inputs) or fuel < 1:
        return None
    if inputs and fuel < 2:
        return None
    if variables_of(*inputs, output):
        return None
    parameters: Binding | None = ()
    for pattern, actual in zip((*contract.inputs, contract.output), (*inputs, output)):
        if (parameters := match_type(pattern, actual, parameters)) is None:
            return None
    if contract.variables != dict(parameters).keys():
        return None
    instance = contract.instance(parameters)
    slots = []
    for available, goal in instance.slots if index is not None else ():
        _, route = plan_stable(index, available, goal, fuel - 1)
        if route is None:
            return None
        slots.append(route)
    return Apply(module, tuple(Given(t, i) for i, t in enumerate(inputs)), tuple(slots), parameters)
