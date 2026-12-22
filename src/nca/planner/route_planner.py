"""The Elisa planner over installed modules (``nca/native/planner``).

It finds what the reference search of ``nca.planner`` and ``nca.optimize`` finds, for every library
and ground request, and keeps its results as modules are added. Here contracts are written as text,
and plans, which it returns as rows of numbers, become ``Plan`` objects.
"""

from __future__ import annotations

import sys
from collections.abc import Sequence, Set
from types import ModuleType
from typing import Any

from nca import native
from nca.abi import Contract, Module, TypeId
from nca.planner.specialize import UnsupportedContract
from nca.planner.terms import Apply, Given, Map, Plan

MOST_STEPS = 1 << 24
"""The goals and priced choices one request may take before the planner gives it up."""

MOST_NESTED = 2000
"""How many goals may nest in one request. Each takes about 2 KB of the thread's stack."""

_UNSUPPORTED = {"Malformed": "malformed request types", "Open": "open request types",
                "Price": "a price is not a number or a length no count"}


def contract_text(contract: Contract) -> str:
    """``contract`` as the native planner reads it, for example ``(?a -> ?b) seq[?a] -> seq[?b]``."""
    slots = [f"({' '.join((*inputs, '->', output))})" for inputs, output in contract.slots]
    return " ".join((*slots, *contract.inputs, "->", contract.output))


def _calls(module: Module) -> list[float]:
    """Each slot's worst-case and expected calls. A slot without a declaration is not charged."""
    manifest = module.manifest
    expected = manifest.calls if manifest.expected_calls is None else manifest.expected_calls
    return [number for slot in range(len(manifest.contract.slots)) for calls in (manifest.calls, expected)
            for number in ((calls[slot].fixed, calls[slot].per_element) if slot < len(calls) else (0.0, 0.0))]


class RoutePlanner:
    """The native planner with ``modules`` installed in order."""

    def __init__(self, kernel: ModuleType, modules: Sequence[Module] = ()) -> None:
        self.modules: list[Module] = []
        self._kernel = kernel
        self._planner = kernel.create(MOST_STEPS, MOST_NESTED)
        self._types: list[TypeId] = []
        self._plans: dict[int, Plan] = {}
        self.install(modules)

    @classmethod
    def available(cls, modules: Sequence[Module] = ()) -> RoutePlanner:
        """A planner, or ``UnsupportedContract`` without the compiled extension."""
        kernel = native.load("planner")
        if kernel is None:
            raise UnsupportedContract("missing planner extension")
        return cls(kernel, modules)

    def install(self, modules: Sequence[Module]) -> None:
        """Install further modules after the others. No route found before changes (Theorem 3.3)."""
        if modules:
            self._kernel.install(
                self._planner, "\n".join([contract_text(m.manifest.contract) for m in modules]).encode(),
                [float(m.manifest.cost) for m in modules], [calls for m in modules for calls in _calls(m)])
            self.modules += modules

    def shallow(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int]) -> Plan | None:
        """The first plan at the least depth."""
        found = self._ask(self._kernel.shallow, available, goal, fuel, required)
        return self._decoded(found["nodes"]).get(found["plan"])

    def stable(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int],
               ) -> tuple[int, Plan | None]:
        """The plan of the shortest prefix of the modules that has one and that prefix's length, or the
        number of modules and ``None``."""
        found = self._ask(self._kernel.stable, available, goal, fuel, required)
        return found["run"], self._decoded(found["nodes"]).get(found["plan"])

    def priced(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int], length: int,
               expected: bool, errors: Sequence[float] = ()) -> list[tuple[Plan, float, float]]:
        """The cheapest plan with its cost and 0. With each module's error rate, not a number where it is
        unknown, every plan no other beats in cost and error bound, with both."""
        count = length if type(length) is int and length < 1 << 63 else -1
        found = self._ask(self._kernel.priced, available, goal, fuel, required, count, expected,
                          sys.version_info >= (3, 12), errors)
        plans = self._decoded(found["nodes"])
        return [(plans[plan], cost, risk) for plan, cost, risk in zip(found["plans"], found["costs"], found["risks"])]

    def _ask(self, search: Any, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int],
             *rest: Any) -> Any:
        request = " ".join((*available, "->", goal)).encode()
        try:
            return search(self._planner, request, len(available), fuel, sorted(required), *rest)
        except self._kernel.PlannerError as error:
            reason = _UNSUPPORTED.get(error.variant)
            if reason is None:
                raise
            raise UnsupportedContract(reason) from error

    def _decoded(self, words: list[int]) -> dict[int, Plan]:
        """The plans found so far by their numbers, with those ``words`` describes."""
        plans, at = self._plans, 0
        while at < len(words):
            number, first = words[at], at + 2
            at = first + words[at + 1]
            if number not in plans:
                plans[number] = self._plan(words[first], words[first + 1:at])
        return plans

    def _plan(self, kind: int, words: list[int]) -> Plan:
        plans = self._plans
        if kind == -1:
            return Given(self._type(words[0]), None if words[1] < 0 else words[1])
        if kind == -2:
            return Map(self._type(words[0]), plans[words[1]], plans[words[2]])
        contract = self.modules[kind].manifest.contract
        arguments = len(contract.inputs)
        slots = arguments + len(contract.slots)
        return Apply(self.modules[kind], tuple([plans[node] for node in words[:arguments]]),
                     tuple([plans[node] for node in words[arguments:slots]]),
                     tuple(zip(sorted(contract.variables), map(self._type, words[slots:]))))

    def _type(self, number: int) -> TypeId:
        if number >= len(self._types):
            self._types += self._kernel.type_names(self._planner, len(self._types)).decode().split()
        return self._types[number]
