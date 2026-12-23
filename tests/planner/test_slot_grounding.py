"""Planning with contracts whose slots open scopes that their inputs determine."""

from dataclasses import dataclass
from random import Random

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.index import ProducerIndex
from nca.optimize import _reference_min, _reference_pareto
from nca.planner import _shallow, plan_batch, RoutePlanner, RouteRequests
from nca.router import infer

pytestmark = pytest.mark.skipif(native.load("planner") is None, reason="native planner disabled")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot execute an expert")


# Generic declarations whose output and slots name only variables of their inputs,
# among them slots over a sequence's element and slots that build a new scope.
GENERIC = (
    Contract(("seq[?a]", "?a"), "?a", ((("?a", "?a"), "?a"),)),
    Contract(("seq[?a]",), "?a"),
    Contract(("?x",), "box[?x]", ((("?x",), "pair[?x,?x]"),)),
    Contract(("box[?a]",), "?a"),
    Contract(("?a",), "?a", ((("?a",), "?a"),)),
)
GROUND = (
    Contract(("a",), "seq[b]"),
    Contract(("b", "b"), "b"),
    Contract(("b",), "pair[b,b]"),
    Contract(("a",), "pair[a,a]"),
    Contract(("b",), "a"),
    Contract((), "seq[a]"),
    Contract(("pair[b,b]",), "c"),
)
GOALS = ("a", "b", "c", "box[a]", "box[b]", "pair[a,a]", "seq[b]")


def library(rng: Random) -> list[Module]:
    chosen = rng.sample(GENERIC, rng.randint(1, 3)) + rng.sample(GROUND, rng.randint(2, 5))
    rng.shuffle(chosen)
    return [Declaration(Manifest(str(index), "1", contract, rng.choice((0., 1., 2.)),
                                 tuple(Calls(1., .5) for _ in contract.slots)))
            for index, contract in enumerate(chosen)]


def test_prices_match_both_reference_recursions() -> None:
    rng, found = Random(1213), 0
    for _ in range(24):
        modules = library(rng)
        available = tuple(rng.sample(("a", "b", "seq[b]", "a"), rng.randint(1, 2)))
        errors = {m.manifest.ref: rng.choice((0., .01, .05)) for m in modules}
        requests, planner = RouteRequests([(available, goal) for goal in GOALS]), RoutePlanner.available(modules)
        for fuel in (1, 3):
            cheapest = planner.prices(requests, (0, 2), fuel)
            fronts = planner.prices(requests, (0, 2), fuel, rates=[*errors.values()] * 2)
            for request, goal in enumerate(GOALS):
                for query, length in enumerate((0, 2)):
                    reference = _reference_min(modules, available, goal, length, fuel)
                    options = [option[:2] for option in cheapest.options(request, query)]
                    assert options == ([] if reference is None else [reference])
                    assert all(infer(modules, available, route) == goal for route, _ in options)
                    assert fronts.options(request, query) == [
                        (option.plan, option.cost, option.error)
                        for option in _reference_pareto(modules, available, goal, length, errors, fuel)]
                    found += len(options)
    assert found > 100


def test_routes_match_the_reference_search() -> None:
    rng = Random(1214)
    for _ in range(24):
        modules = library(rng)
        available = tuple(rng.sample(("a", "b", "seq[b]"), rng.randint(1, 2)))
        for fuel in (2, 3):
            assert list(plan_batch(modules, [(available, goal) for goal in GOALS], fuel=fuel)) == [
                _shallow(ProducerIndex(modules), len(modules), available, goal, fuel, frozenset()) for goal in GOALS]
