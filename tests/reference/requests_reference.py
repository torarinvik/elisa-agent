"""What installed signatures can be asked, and calls of a named expert, as Python found them, by which the kernel is tested."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from itertools import chain

from nca.abi import (Contract, Message, Module, Request, Term, Var, VarName, format_type, match_type, parse_type, substitute,
                     type_variables)
from nca.planner.requests import RequestCandidate, RequestTemplates
from nca.planner.terms import Apply, Given, Plan
from reference.index_reference import ProducerIndex
from reference.planning_reference import plan_stable


def candidates(templates: RequestTemplates, messages: Sequence[Message], work: int | None) -> Iterator[RequestCandidate]:
    remaining = None if work is None else iter(range(work))
    terms = tuple(parse_type(message.type_id) for message in messages)
    if any(type_variables(term) for term in terms):
        raise ValueError("request evidence must have ground types")
    groups: dict[str | None, list[Contract]] = {}
    for module in templates._firsts:
        contract = module.manifest.contract
        head = _head(parse_type(contract.inputs[0])) if contract.inputs else ""
        groups.setdefault(head, []).append(contract)
    heads = dict.fromkeys(("", *map(_head, terms), None)) if terms else ("",)
    for contract in chain.from_iterable(groups.get(head, ()) for head in heads):
        if remaining is not None and next(remaining, None) is None:
            return
        for request in _bindings(contract, messages, terms, remaining):
            yield RequestCandidate(request, templates._providers[contract.inputs, contract.output])


def _head(term: Term) -> str | None:
    """A type's constructor, or ``None`` for a variable."""
    return None if isinstance(term, Var) else term.name


def _bindings(contract: Contract, messages: Sequence[Message], terms: Sequence[Term],
              remaining: Iterator[int] | None) -> Iterator[Request]:
    patterns = tuple(map(parse_type, contract.inputs))
    output = parse_type(contract.output)
    inputs: list[tuple[str, object]] = []

    def visit(position: int, binding: dict[VarName, Term]) -> Iterator[Request]:
        if position == len(patterns):
            result = substitute(output, binding)
            if not type_variables(result):
                yield Request(format_type(result), tuple(inputs))
            return
        for message, term in zip(messages, terms):
            if remaining is not None and next(remaining, None) is None:
                return
            extended = binding.copy()
            if match_type(patterns[position], term, extended):
                inputs.append((message.type_id, message.payload))
                yield from visit(position + 1, extended)
                inputs.pop()

    yield from visit(0, {})


def bound_route(module: Module, inputs: tuple[str, ...], output: str, index: ProducerIndex | None,
                fuel: int) -> Plan | None:
    contract = module.manifest.contract
    if len(inputs) != len(contract.inputs) or fuel < 1:
        return None
    if inputs and fuel < 2:
        return None
    binding: dict[VarName, Term] = {}
    for pattern, actual in zip((*contract.inputs, contract.output), (*inputs, output)):
        term = parse_type(actual)
        if type_variables(term) or not match_type(parse_type(pattern), term, binding):
            return None
    if contract.variables != binding.keys():
        return None
    parameters = tuple(sorted((name, format_type(term)) for name, term in binding.items()))
    instance = contract.instance(parameters)
    slots = []
    for available, goal in instance.slots if index is not None else ():
        _, route = plan_stable(index, available, goal, fuel - 1)
        if route is None:
            return None
        slots.append(route)
    return Apply(module, tuple(Given(t, i) for i, t in enumerate(inputs)), tuple(slots), parameters)
