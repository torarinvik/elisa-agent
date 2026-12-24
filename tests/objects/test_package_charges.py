"""What Elisa says that the route of a package costs, against a walk through the route in Python."""

from __future__ import annotations

from random import Random
from typing import Any

import package_charges as reference
import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest
from nca.packages import Requirement, package_charge
from nca.planner import Apply, Given, Map, Plan

pytestmark = pytest.mark.skipif(native.load("judging") is None, reason="needs the judging kernel")
SLOT = (("a",), "a")


class Expert:
    def __init__(self, name: str, inputs: int, slots: int = 0, calls: tuple[Calls, ...] = (), cost: float = 1.0) -> None:
        self.manifest = Manifest(name, "1", Contract(("a",) * inputs, "a", (SLOT,) * slots), cost=cost, calls=calls)

    def invoke(self, *given: Any) -> Any:
        return given


def expert(random: Random, name: str) -> Expert:
    slots = random.randrange(3)
    calls = tuple(Calls(random.choice([0., 1., 2., .5]), random.choice([0., 1., .25])) for _ in range(slots))
    return Expert(name, random.randrange(3), slots, calls if random.random() < .8 else (), random.choice([0., 1., .1, 1e6]))


@pytest.mark.parametrize("seed", range(80))
def test_a_route_costs_and_calls_as_a_walk_through_it_says(seed: int) -> None:
    random = Random(seed)
    slots = [Requirement("package", "1", place, SLOT) for place in range(random.randrange(4))]
    experts: list[Any] = [*slots, *(expert(random, f"e{place}") for place in range(4))]
    routes: list[Plan] = [Given("a")]
    for _ in range(random.randrange(1, 9)):
        module = random.choice(experts)
        contract = module.manifest.contract
        routes.append(Map("a", random.choice(routes), random.choice(routes)) if random.random() < .2 else Apply(
            module, tuple(random.choice(routes) for _ in contract.inputs), tuple(random.choice(routes) for _ in contract.slots)))
    for length in (0, 1, 7):
        assert package_charge(routes[-1], length, slots) == reference.package_charge(routes[-1], length, slots)


def test_the_calls_of_a_map_within_a_map_are_not_declared() -> None:
    slot = Requirement("package", "1", 0, SLOT)
    each = Map("a", Apply(slot, (Given("a"),)), Given("a"))
    assert package_charge(each, 3, [slot]) == (0.0, (Calls(0.0, 1.0),))
    assert package_charge(Map("a", each, Given("a")), 3, [slot]) == (0.0, ())


def test_a_long_route_needs_no_deeper_stack() -> None:
    step, route = Expert("step", 1), Given("a")
    for _ in range(5_000):
        route = Apply(step, (route,))
    assert package_charge(route, 1, []) == (5_000.0, ())


def test_a_length_that_is_none_is_refused() -> None:
    with pytest.raises(ValueError, match="out of range"):
        package_charge(Given("a"), -1, [])
