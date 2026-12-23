"""Plan with a library that has callable slots and maps, for changing givens.

`batched` installs the library, answers a batch of requests in one native call and
reads all plans back. Setup checks every request against the independent reference search.
"""

from __future__ import annotations

import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from nca.abi import Calls, Contract, Manifest, Module
from nca.planner import plan_batch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
from reference import planning_reference  # noqa: E402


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
BATCH = 64


def batched() -> Callable[[], int]:
    """Answer a batch of requests over changing givens in one call and read every plan."""
    modules = library()
    requests = [REQUESTS[item % len(REQUESTS)] for item in range(BATCH)]
    expected = [planning_reference.plan(modules, available, goal, FUEL) for available, goal in requests]
    if list(plan_batch(modules, requests, fuel=FUEL)) != expected:
        raise RuntimeError("the batch disagrees with the reference search")

    def run() -> int:
        # A new library and reading every plan, whose terms this builds, are timed too.
        return len(list(plan_batch(modules, requests, fuel=FUEL)))

    return run
