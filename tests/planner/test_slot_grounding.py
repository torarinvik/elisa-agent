"""Native scoped grounding of declarations whose slots their inputs determine."""

import warnings
from collections.abc import Callable
from dataclasses import dataclass
from random import Random
from typing import Any

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.index import ProducerIndex
from nca.optimize import GroundPlanner, _reference_min, _reference_pareto
from nca.planner.ground import UnsupportedContract
from nca.planner import _shallow, plan
from nca.planner import ground
from nca.planner.scoped_batch import scoped_shallow
from nca.router import infer

pytestmark = pytest.mark.skipif(native.load("planning") is None, reason="native planner disabled")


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


def counting(monkeypatch: pytest.MonkeyPatch) -> list[int]:
    calls: list[int] = []
    original: Callable[..., Any] = ground.install_scopes

    def counted(*arguments: Any, **options: Any) -> Any:
        calls.append(1)
        return original(*arguments, **options)

    monkeypatch.setattr(ground, "install_scopes", counted)
    return calls


def test_scoped_grounding_matches_both_search_oracles(monkeypatch: pytest.MonkeyPatch) -> None:
    rng = Random(1213)
    calls = counting(monkeypatch)
    for _ in range(24):
        modules = library(rng)
        available = tuple(rng.sample(("a", "b", "seq[b]", "a"), rng.randint(1, 2)))
        errors = {m.manifest.ref: rng.choice((0., .01, .05)) for m in modules}
        planner = GroundPlanner(modules, available, goals=GOALS, specialization_fuel=3)
        for fuel in (1, 3):
            plans = planner.solve([0, 2], fuel=fuel)
            for goal in GOALS:
                fronts = planner.frontiers([0, 2], goal, errors, fuel=fuel)
                for query, length in enumerate((0, 2)):
                    result = plans.result(query, goal)
                    assert result == _reference_min(modules, available, goal, length, fuel)
                    if result:
                        assert infer(modules, available, result[0]) == goal
                    assert fronts.result(query) == _reference_pareto(
                        modules, available, goal, length, errors, fuel)
    assert calls


def test_slot_plans_stay_native_and_match_python_search(monkeypatch: pytest.MonkeyPatch) -> None:
    rng = Random(1214)
    calls = counting(monkeypatch)
    for _ in range(24):
        modules = library(rng)
        available = tuple(rng.sample(("a", "b", "seq[b]"), rng.randint(1, 2)))
        for goal in GOALS:
            for fuel in (2, 3):
                with warnings.catch_warnings():
                    warnings.simplefilter("error")
                    found = plan(modules, available, goal, fuel=fuel)
                assert found == _shallow(ProducerIndex(modules), len(modules), available, goal,
                                         fuel, frozenset())
    assert calls


def test_a_batch_answers_every_request_as_the_reference_search() -> None:
    # One call answers each request in turn, reusing its buffers, so a mark or a column left
    # by one request must never reach the next.
    rng = Random(1215)
    kernel = native.load("planning")
    assert kernel is not None
    for _ in range(16):
        modules = library(rng)
        requests = [(tuple(rng.sample(("a", "b", "seq[b]"), rng.randint(1, 2))), goal)
                    for goal in GOALS for _ in range(2)]
        rng.shuffle(requests)
        index = ProducerIndex(modules)
        for fuel in (2, 3):
            plans = scoped_shallow(kernel, modules, requests, fuel=fuel, specialization_fuel=3)
            assert len(plans) == len(requests)
            for found, (available, goal) in zip(plans, requests, strict=True):
                assert found == _shallow(index, len(modules), available, goal, fuel, frozenset())


def test_batch_iteration_shares_only_identical_witnesses() -> None:
    from nca.planner import plan_batch

    module = Declaration(Manifest("wrap", "1", Contract(("?x",), "box[?x]")))
    requests = [(("a",), "box[a]"), (("b",), "box[b]"), (("a",), "missing")]
    plans = plan_batch([module], requests * 2, fuel=2)
    results = list(plans)
    assert results == plans[:]
    assert results[0] is results[3] and results[0] != results[1]
    assert results[2] is None
    plans.statuses[3] = 4
    with pytest.raises(MemoryError, match="request 3"):
        list(plans)


def test_public_batch_rejects_replaced_manifests() -> None:
    from nca.planner import plan_batch, ScopedRequests

    module = Declaration(Manifest("producer", "1", Contract(("a",), "b")))
    requests = [(("a",), "b"), (("a",), "c")]
    packed = ScopedRequests([module], requests)
    assert list(plan_batch([module], packed, fuel=2)) == [plan([module], *row, fuel=2) for row in requests]
    module.manifest = Manifest("producer", "2", Contract(("a",), "c"))
    with pytest.raises(ValueError, match="earlier manifests"):
        plan_batch([module], packed, fuel=2)
    assert list(plan_batch([module], requests, fuel=2)) == [plan([module], *row, fuel=2) for row in requests]


def test_a_batch_reports_the_request_that_exhausts_its_budget() -> None:
    modules = [Declaration(Manifest("wrap", "1", GENERIC[2], 0., (Calls(1., .5),))),
               Declaration(Manifest("pair", "1", GROUND[3]))]
    kernel = native.load("planning")
    assert kernel is not None
    plans = scoped_shallow(kernel, modules, [(("a",), "box[a]"), (("a",), "pair[a,a]")],
                           fuel=3, specialization_fuel=3, max_specialization_bytes=24)
    with pytest.raises(MemoryError):
        plans[0]
    with pytest.raises(ValueError, match="specialization_fuel"):
        scoped_shallow(kernel, modules, [], fuel=4, specialization_fuel=3)


def test_scoped_grounding_reports_an_exhausted_budget() -> None:
    modules = [Declaration(Manifest("wrap", "1", GENERIC[2], 0., (Calls(1., .5),))),
               Declaration(Manifest("pair", "1", GROUND[3]))]
    with pytest.raises(MemoryError):
        GroundPlanner(modules, ("a",), goals=("box[a]",), specialization_fuel=3,
                      max_specialization_bytes=24)


def test_unpriced_slots_plan_natively_and_refuse_priced_queries() -> None:
    member = Declaration(Manifest("member", "1", Contract(("a",), "b")))
    owner = Declaration(Manifest("owner", "1", Contract((), "result", ((("a",), "b"),))))
    modules: list[Module] = [owner, member]
    planner = GroundPlanner(modules, (), goals=("result",), specialization_fuel=3)
    route = _shallow(ProducerIndex(modules), len(modules), (), "result", 3, frozenset())
    assert route is not None and planner.shallow("result", fuel=3) == route
    with pytest.raises(UnsupportedContract, match="priced"):
        planner.solve([1], fuel=3)
    with pytest.raises(UnsupportedContract, match="priced"):
        planner.frontiers([1], "result", {}, fuel=3)


@pytest.mark.parametrize("invalid", [-1.0, float("inf"), float("nan"), 10**400])
@pytest.mark.parametrize("field", ["cost", "fixed", "per_element"])
def test_invalid_ground_prices_preserve_depth_queries(field: str, invalid: float) -> None:
    member = Declaration(Manifest("member", "1", Contract(("a",), "b")))
    contract = Contract((), "result", ((("a",), "b"),))
    charge = Calls(invalid if field == "fixed" else 1., invalid if field == "per_element" else 0.)
    owner = Declaration(Manifest("owner", "1", contract, cost=invalid if field == "cost" else 1.,
                                 calls=(charge,), expected_calls=(Calls(1., 0.),)))
    modules: list[Module] = [member, owner]
    planner = GroundPlanner(modules, ())
    assert planner.shallow("result") is not None
    with pytest.raises(UnsupportedContract, match="priced"):
        planner.solve([1])
    expected = GroundPlanner(modules, (), expected=True)
    if field == "cost":
        with pytest.raises(UnsupportedContract, match="priced"):
            expected.solve([1])
    else:
        assert expected.solve([1]).result(0, "result") is not None
