"""Install a library with callable slots and maps on changing givens, then plan.

Each request grounds the generic declarations scope by scope in Elisa (THEORY
§2.19), installs the scoped graph and answers one shallow query. Setup checks
every request against the independent reference search.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from itertools import cycle

from nca.abi import Calls, Contract, Manifest, Module
from nca.index import ProducerIndex
from nca.optimize import GroundPlanner
from nca.planner import Plan, _shallow


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("search must never invoke a module")


def library() -> list[Module]:
    """A fold over sequences, a scope-opening wrapper, unwrapping and ground steps."""
    contracts = [
        Contract(("seq[?a]", "?a"), "?a", ((("?a", "?a"), "?a"),)),
        Contract(("?x",), "box[?x]", ((("?x",), "pair[?x,?x]"),)),
        Contract(("box[?a]",), "?a"),
        Contract(("a",), "seq[b]"),
        Contract(("b", "b"), "b"),
        Contract(("b",), "pair[b,b]"),
        Contract(("a",), "pair[a,a]"),
        Contract(("b",), "c"),
        Contract(("pair[b,b]",), "d"),
    ]
    return [Declaration(Manifest(f"m{index}", "1", contract, 1. + index % 3,
                                 tuple(Calls(1., .5) for _ in contract.slots)))
            for index, contract in enumerate(contracts)]


REQUESTS = ((("a", "b"), "d"), (("a",), "b"), (("seq[b]", "b"), "c"), (("a", "seq[b]"), "box[c]"))
FUEL = 3


def installation() -> Callable[[], int]:
    """Ground, install and answer one request per call, cycling the givens."""
    modules = library()
    index = ProducerIndex(modules)

    def answer(available: tuple[str, ...], goal: str) -> Plan | None:
        planner = GroundPlanner(modules, available, goals=(goal,), specialization_fuel=FUEL)
        return planner.shallow(goal, fuel=FUEL)

    for available, goal in REQUESTS:
        if answer(available, goal) != _shallow(index, len(modules), available, goal, FUEL, frozenset()):
            raise RuntimeError("scoped grounding disagrees with the reference search")
    requests = cycle(REQUESTS)

    def run() -> int:
        answer(*next(requests))
        return 1

    return run
