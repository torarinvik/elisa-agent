"""Installation boundary for native contract instances."""

from __future__ import annotations

import sys
from array import array
from collections.abc import Sequence
from dataclasses import dataclass
from types import ModuleType

from nca.abi import App, Binding, Contract, Module, Term, TypeId, Var, elem_type, parse_type, seq_type

DEFAULT_SPECIALIZATION_BYTES = 64 * 1024 * 1024


@dataclass(frozen=True, slots=True)
class Instance:
    module: Module
    contract: Contract
    binding: Binding = ()


def _types(contract: Contract) -> tuple[TypeId, ...]:
    return (contract.output, *contract.inputs,
            *(t for inputs, target in contract.slots for t in (*inputs, target)))


def _contains_sequence(term: Term) -> bool:
    return isinstance(term, App) and ((term.name == "seq" and len(term.args) == 1)
                                     or any(map(_contains_sequence, term.args)))


def supported_instances(modules: Sequence[Module], available: Sequence[TypeId],
                        goals: Sequence[TypeId]) -> bool:
    """Check whether native enumeration preserves the reference binding order."""
    contracts = [m.manifest.contract for m in modules]
    if any(c.free for c in contracts):
        # With a single scope and no map sources, every argument is a given
        # or a producer output. A later producer of the same type could become
        # the first viable one at a different depth, changing tie order.
        if any(c.polymorphic or c.slots for c in contracts):
            return False
        first: dict[TypeId, Contract] = {}
        for contract in contracts:
            prior = first.setdefault(contract.output, contract)
            if (prior.inputs and prior.inputs != contract.inputs
                    and contract.output not in available):
                return False
        return all(elem_type(t) is None for t in (*available, *first))
    if not any(c.polymorphic and (isinstance(parse_type(c.output), Var)
                                  or elem_type(c.output) is not None) for c in contracts):
        return True
    return not any(_contains_sequence(parse_type(t))
                   for t in (*available, *goals, *(t for c in contracts for t in _types(c))))


class _Program:
    def __init__(self) -> None:
        self.constructors: dict[tuple[str, int], int] = {}
        self.tokens = array("q")
        self.ends = array("q")
        self.names: list[tuple[str, ...]] = []

    def encode(self, destination: array[int], term: Term, names: dict[str, int]) -> None:
        if isinstance(term, Var):
            if not isinstance(term.name, str):
                raise ValueError("scoped variable at the installation boundary")
            destination.append(names.setdefault(term.name, -1 - len(names)))
            return
        key = (term.name, len(term.args))
        destination.append(self.constructors.setdefault(key, len(self.constructors)))
        for arg in term.args:
            self.encode(destination, arg, names)

    def register(self, types: tuple[TypeId, ...]) -> None:
        names: dict[str, int] = {}
        for t in types:
            self.encode(self.tokens, parse_type(t), names)
        self.names.append(tuple(names))
        self.ends.append(len(self.tokens))


def specialize(kernel: ModuleType, modules: Sequence[Module],
               available: Sequence[TypeId], goals: Sequence[TypeId],
               fuel: int, budget: int) -> list[Instance]:
    """Enumerate ground instances in Elisa, then unpack in registration order."""
    if not goals or fuel < 0 or not 0 <= budget <= sys.maxsize:
        raise ValueError("specialization requires goals, nonnegative fuel and a valid budget")
    program = _Program()
    seeds = array("q")
    join = any(m.manifest.contract.free for m in modules)
    targets = dict.fromkeys(available if join else goals)
    for module in modules:
        contract = module.manifest.contract
        program.register(_types(contract))
        if not contract.polymorphic and elem_type(contract.output) is not None:
            targets[contract.output] = None
    # Mapping a sequence introduces its element as the body goal. Ground
    # sequence producers above supply the possible source goals.
    if not join:
        program.register((seq_type("?element"), "?element"))
    for target in targets:
        program.encode(seeds, parse_type(target), {})
    constructors = tuple(program.constructors)
    arities = array("q", (arity for _, arity in constructors))
    maximum = budget // 16
    capacity = min(maximum, max(64, 4 * (len(program.tokens) + len(seeds))))
    while True:
        pool = array("q", [0]) * capacity
        records = array("q", [0]) * capacity
        try:
            if join:
                used = kernel.join(arities, program.tokens, program.ends, seeds, pool, records)
            else:
                used = kernel.specialize(arities, program.tokens, program.ends, seeds, fuel,
                                         pool, records)
        except kernel.PlanningError as error:
            if error.code != 4:
                raise
            if capacity >= maximum:
                raise MemoryError("instances exceed max_specialization_bytes") from error
            capacity = min(maximum, 2 * capacity)
        else:
            break

    def decode(first: int, stop: int) -> TypeId:
        stack: list[str] = []
        for token in reversed(pool[first:stop]):
            name, arity = constructors[token]
            if arity:
                name += "[" + ",".join(stack.pop() for _ in range(arity)) + "]"
            stack.append(name)
        return stack[0]

    terms: dict[int, TypeId] = {}
    cursor = 0
    while cursor < used["terms"]:
        terms[cursor] = decode(cursor + 1, pool[cursor])
        cursor = pool[cursor]

    grouped: list[list[Instance]] = [[] for _ in modules]
    stream = iter(records[:used["records"]])
    for index in stream:
        output = terms[next(stream)]
        if index == len(modules):
            # The synthetic map-body dependency has one binding and one input.
            next(stream)
            next(stream)
            next(stream)
            continue
        module = modules[index]
        original = module.manifest.contract
        binding = tuple(sorted((name, decode(next(stream), next(stream)))
                               for name in program.names[index]))
        inputs = tuple(terms[next(stream)] for _ in original.inputs)
        slots = tuple((tuple(terms[next(stream)] for _ in args), terms[next(stream)])
                      for args, _ in original.slots)
        contract = Contract(inputs, output, slots, original.relevant) if binding else original
        grouped[index].append(Instance(module, contract, binding))
    return [item for group in grouped for item in group]
