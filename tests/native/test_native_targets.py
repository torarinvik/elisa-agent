"""Targets searched together over native experts, and the plans that routes stand for (`nca.learning.native_search`)."""

from __future__ import annotations

import random
from pathlib import Path
from typing import Any

import pytest
from repeated import growth

from nca import native
from nca.abi import Contract, Manifest, TypeId
from nca.learning.native_search import NativeEnumeration, NativeWitnessLibrary, propose_many_native
from nca.learning.witness import Example, Specification, propose
from nca.planner import Apply, Given, Plan

pytestmark = pytest.mark.skipif(native.load("episodes") is None, reason="needs the native episodes kernel")
TYPES = ("a", "b", "seq[a]", "pair[a,b]")


class Expert:
    def __init__(self, number: int, contract: Contract) -> None:
        self.manifest = Manifest(f"sample.expert{number}", "1", contract, effects=frozenset())

    def invoke(self, *inputs: Any) -> Any:
        raise AssertionError("nothing runs here")


CONTRACTS = (Contract((), "a"), Contract(("?x",), "seq[?x]"), Contract(("?y", "?x"), "pair[?x,?y]"),
             Contract(("seq[?x]",), "?y", ((("?x",), "?y"), ((), "b"))), Contract((), "?z", ((("a", "?z"), "?z"),)))


def written(source: random.Random, experts: list[Expert], inputs: tuple[TypeId, ...], depth: int) -> tuple[Plan, list[int]]:
    """A random plan from some inputs, which need not fit together, and its words."""
    if inputs and (depth == 0 or source.random() < .3):
        place = source.randrange(len(inputs))
        return Given(inputs[place], place), [-1 - place]
    number = source.randrange(len(experts)) if depth else 0
    contract = experts[number].manifest.contract
    names = sorted(contract.variables)
    chosen = [source.randrange(len(TYPES)) for _ in names]
    binding = tuple((name, TYPES[place]) for name, place in zip(names, chosen, strict=True))
    parts = [written(source, experts, inputs, depth - 1) for _ in contract.inputs]
    slots = [written(source, experts, taken, depth - 1) for taken, _ in contract.instance(binding).slots]
    return (Apply(experts[number], tuple(plan for plan, _ in parts), tuple(plan for plan, _ in slots), binding),
            [number, *chosen, *(word for _, words in (*parts, *slots) for word in words)])


def test_a_route_is_read_as_the_plan_that_it_writes() -> None:
    experts = [Expert(number, contract) for number, contract in enumerate(CONTRACTS)]
    inputs = ("a", "seq[a]")
    library = NativeWitnessLibrary(experts, [Path("none")] * len(experts), Contract(inputs, "a"), types=TYPES)
    source = random.Random(1)
    for _ in range(3000):
        plan, words = written(source, experts, inputs, source.randrange(5))
        assert library.plan(words) == plan
    for words in ([], [1], [1, 0], [3, 0, 1, -1], [2, 0, 1, -1]):
        with pytest.raises(Exception, match="NumberingError|Malformed|malformed"):
            library.plan(words)
    for words in ([-3], [5], [1, 9, -1]):
        with pytest.raises(IndexError):
            library.plan(words)


def encoded(typ: TypeId, value: int) -> bytes:
    assert typ in TYPES
    return str(value).encode() * (value + 1)


def test_targets_get_the_plans_of_the_search_by_suggestions() -> None:
    source, found = random.Random(2), 0
    for _ in range(300):
        contract = Contract(tuple(source.choices(TYPES, k=source.randint(1, 3))), source.choice(TYPES))
        targets = [Specification(contract, tuple(Example(tuple(source.randrange(2) for _ in contract.inputs), source.randrange(2))
                                                 for _ in range(source.randint(1, 3)))) for _ in range(source.randint(1, 9))]
        plans = propose_many_native((), (), targets, types=TYPES, depth=2, expansions=9, encode=encoded)
        assert plans == [propose((), target, types=TYPES, depth=2, expansions=9, execution_budget=1, fallback=lambda goal, fuel: None)
                         for target in targets]
        found += sum(plan is not None for plan in plans)
    assert found > 100


def test_what_cannot_be_searched_is_refused() -> None:
    contract = Contract(("a",), "a")
    fine = Specification(contract, (Example((1,), 1),))
    for targets in ([], [fine, Specification(Contract(("b",), "a"), (Example((1,), 1),))], [Specification(contract, ())],
                    [Specification(contract, (Example((1,), 1),), frozenset({0}))]):
        with pytest.raises(ValueError, match="one contract"):
            propose_many_native((), (), targets, types=TYPES, depth=1, expansions=1, encode=encoded)
    with pytest.raises(ValueError, match="query limit"):
        propose_many_native((), (), [fine], types=TYPES, depth=1, expansions=1, encode=encoded, query_limit=-1)
    with pytest.raises(TypeError):
        propose_many_native((), (), [fine], types=TYPES, depth=1, expansions=1, encode=lambda typ, value: value)  # type: ignore[arg-type, return-value]
    with pytest.raises(ZeroDivisionError):
        propose_many_native((), (), [fine], types=TYPES, depth=1, expansions=1, encode=lambda typ, value: bytes(1 // 0))
    assert NativeEnumeration((), (), contract, types=TYPES).plan([-1]) == Given("a", 0)


@pytest.mark.parametrize("step", (
    "assert propose_many_native((), (), targets, types=('a',), depth=1, expansions=9, encode=lambda typ, value: bytes(value))[0]",
    "library.plan([1, 0, 1, -1, 0])"))
def test_long_use_takes_no_more_memory(step: str) -> None:
    prepare = """
from pathlib import Path
from nca.abi import Contract, Manifest
from nca.learning.native_search import *
from nca.learning.native_search import NativeWitnessLibrary
from nca.learning.witness import Example
class Expert:
    def __init__(self, name, contract):
        self.manifest = Manifest(name, '1', contract, effects=frozenset())
targets = [Specification(Contract(('a',), 'a'), (Example((9,), 9),) * 3)] * 20
experts = (Expert('nothing', Contract((), 'a')), Expert('slotted', Contract(('?x',), '?y', (((), '?y'),))))
library = NativeWitnessLibrary(experts, [Path('none')] * 2, Contract(('a',), 'b'), types=('a', 'b'))
"""
    assert growth(prepare, step, 100, 3000) < .15
