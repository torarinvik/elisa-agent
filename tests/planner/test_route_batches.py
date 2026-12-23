"""Batches of requests in one native call against the same requests one by one."""

import math
from array import array
from random import Random

import pytest

from nca import native
from nca.abi import Contract
from nca.optimize import cheapest_within, plan_min
from nca.planner import plan_batch, RouteRequests, route_planner, UnsupportedContract
from nca.planner.route_planner import RoutePlanner
from reference import pricing_reference
from test_route_planner import declared, random_library, random_request, random_type

pytestmark = pytest.mark.skipif(native.load("planner") is None, reason="native planner disabled")


@pytest.mark.parametrize(("polymorphic", "slotted", "seed"), [(0.0, 0.0, 1), (0.3, 0.3, 2), (0.7, 0.2, 3)])
def test_a_batch_gives_what_each_request_alone_gives(polymorphic: float, slotted: float, seed: int) -> None:
    rng, plans, refused = Random(seed), 0, 0
    for _ in range(300):
        modules = random_library(rng, polymorphic, slotted)
        rows = [random_request(rng, modules) for _ in range(rng.randint(0, 8))]
        rows = [(available, rng.choice(("?z", "a[")) if rng.random() < 0.1 else goal, required)
                for available, goal, required in rows]
        fuel, stable = rng.randint(1, 3), rng.random() < 0.5
        requests = [(available, goal) for available, goal, _ in rows]
        batch = plan_batch(modules, requests, fuel=fuel, required=[required for *_, required in rows], stable=stable)
        alone = RoutePlanner.available(modules)
        assert len(batch) == len(rows)
        for index, (available, goal, required) in enumerate(rows):
            if goal in ("?z", "a["):
                refused += 1
                with pytest.raises(UnsupportedContract, match=f"request {index}: "):
                    batch[index]
                continue
            expected = (alone.stable(available, goal, fuel, required) if stable
                        else (len(modules), alone.shallow(available, goal, fuel, required)))
            assert (batch.runs[index], batch[index]) == expected
            plans += expected[1] is not None
    assert plans > 200 and refused > 50


def test_equal_plans_of_a_batch_are_one_object() -> None:
    requests = [(("a",), "box[a]"), (("b",), "box[b]"), (("a",), "missing")]
    plans = plan_batch([declared(Contract(("?x",), "box[?x]"))], requests * 2, fuel=2)
    results = list(plans)
    assert results == plans[:]
    assert results[0] is results[3] and results[0] != results[1]
    assert results[2] is None and plans[-1] is None
    with pytest.raises(IndexError):
        plans[6]


def test_a_request_over_its_limits_leaves_the_others_their_plans(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(route_planner, "MOST_STEPS", 6)
    chain = [declared(Contract((f"t{k}",), f"t{k + 1}"), f"m{k}") for k in range(12)]
    plans = plan_batch(chain, [(("t0",), "t2"), (("t0",), "t12"), (("t0",), "t3")], fuel=20)
    assert plans[0] is not None and plans[2] is not None
    with pytest.raises(RuntimeError, match="request 1") as refusal:
        plans[1]
    assert refusal.value.variant == "Exceeded"  # type: ignore[attr-defined]


def test_written_requests_are_asked_of_a_growing_library_and_of_another() -> None:
    # A name with a line break is no type, and must not shift the requests after it.
    requests = RouteRequests([(("a",), "b"), (("a", "x\ny"), "b"), (("a",), "c")])
    first, second = declared(Contract(("a",), "b"), "first"), declared(Contract(("b",), "c"), "second")
    planner = RoutePlanner.available([first])
    before = planner.routes(requests, 4, stable=True)
    planner.install([second])
    after = planner.routes(requests, 4, stable=True)
    assert before[2] is None and after[2] is not None
    assert before[0] is after[0] is not None and (after.runs[0], after.runs[2]) == (1, 2)
    assert list(plan_batch([second], requests, fuel=4)[::2]) == [None, None]
    with pytest.raises(UnsupportedContract, match="request 1"):
        after[1]
    assert len(planner.routes(RouteRequests([]), 4)) == 0
    with pytest.raises(ValueError, match="required"):
        RouteRequests([(("a",), "b")], [frozenset(), frozenset()])


def test_a_large_batch_lists_every_node_once() -> None:
    rng = Random(8)
    modules = [declared(Contract((f"t{k}",), f"t{k + 1}"), f"m{k}") for k in range(20)]
    requests = [((f"t{rng.randrange(20)}",), f"t{rng.randrange(1, 21)}") for _ in range(4000)]
    plans = plan_batch(modules, requests, fuel=25)
    alone = RoutePlanner.available(modules)
    distinct = {request: alone.shallow(*request, 25, frozenset()) for request in set(requests)}
    assert list(plans) == [distinct[request] for request in requests]
    assert sum(plan is not None for plan in distinct.values()) > 100


@pytest.mark.parametrize(("polymorphic", "slotted", "seed"), [(0.0, 0.3, 1), (0.5, 0.3, 2)])
def test_a_batch_of_prices_gives_what_the_reference_recursions_give(polymorphic: float, slotted: float, seed: int) -> None:
    rng, options = Random(seed), 0
    for _ in range(150):
        modules = random_library(rng, polymorphic, slotted)
        rows = [random_request(rng, modules) for _ in range(rng.randint(1, 4))]
        requests = RouteRequests([(available, goal) for available, goal, _ in rows], [required for *_, required in rows])
        lengths = [rng.choice((0, 1, 7)) for _ in range(rng.randint(1, 3))]
        rates = [[rng.choice((math.nan, 0.0, 0.1, rng.random())) for _ in modules] for _ in lengths]
        fuel, expected, planner = rng.randint(1, 3), rng.random() < 0.5, RoutePlanner.available(modules)
        cheapest = planner.prices(requests, lengths, fuel, expected=expected)
        flat = [rate for row in rates for rate in row]
        frontiers = planner.prices(requests, lengths, fuel, expected=expected, rates=flat)
        within = planner.prices(requests, lengths, fuel, expected=expected, rates=flat, max_error=0.15)
        for request, (available, goal, required) in enumerate(rows):
            for query, length in enumerate(lengths):
                errors = {m.manifest.ref: None if math.isnan(rate) else rate for m, rate in zip(modules, rates[query])}
                least = pricing_reference.plan_min(modules, available, goal, length, fuel, expected, required)
                assert [option[:2] for option in cheapest.options(request, query)] == ([] if least is None else [least])
                front = pricing_reference.plan_pareto(modules, available, goal, length, lambda m: errors[m.manifest.ref],
                                                      fuel, expected, required)
                assert frontiers.options(request, query) == [(o.plan, o.cost, o.error) for o in front]
                best = cheapest_within(front, 0.15)
                assert within.options(request, query) == ([] if best is None else [(best.plan, best.cost, best.error)])
                options += len(front)
    assert options > 80


def test_an_error_bound_takes_the_cheapest_plan_that_keeps_it() -> None:
    modules = [declared(Contract(("a",), "b"), str(cost), cost) for cost in (1.0, 2.0, 4.0)]
    planner, request = RoutePlanner.available(modules), RouteRequests([(("a",), "b")])
    rates = [0.5, 0.25, 0.125] * 2 + [0.5, math.nan, 0.125]
    assert list(planner.prices(request, [1, 1, 1], 2, rates=rates).ends) == [3, 6, 8]
    bounded = planner.prices(request, [1, 1, 1], 2, rates=rates, max_error=0.25)
    assert list(bounded.ends) == [1, 2, 3] and list(bounded.costs) == [2.0, 2.0, 4.0]
    assert list(bounded.risks) == [0.25, 0.25, 0.125]
    assert list(planner.prices(request, [1], 2, rates=rates[:3], max_error=0.1).ends) == [0]


@pytest.mark.parametrize(("polymorphic", "seed"), [(0.0, 3), (0.5, 4)])
def test_each_subset_of_the_inputs_costs_what_a_request_of_its_own_does(polymorphic: float, seed: int) -> None:
    rng, priced = Random(seed), 0
    for _ in range(200):
        modules = [m for m in random_library(rng, polymorphic, 0.2) if not m.manifest.contract.output.startswith("?")]
        if not modules:
            continue
        available, goal, _ = random_request(rng, modules)
        available = (*available, *(random_type(rng, []) for _ in range(2)))
        optional = [k for k in range(len(available)) if rng.random() < 0.7]
        required = frozenset(k for k in range(len(available)) if k not in optional and rng.random() < 0.3)
        lengths = [rng.choice((1, 1, 4)) for _ in range(5)]
        masks = bytes(rng.random() < 0.6 for _ in range(len(optional) * len(lengths)))
        costs = RoutePlanner.available(modules).subset_prices(available, goal, optional, masks, lengths, 3,
                                                              required=required)
        for row, length in enumerate(lengths):
            present = masks[row * len(optional):(row + 1) * len(optional)]
            missing = {place for place, there in zip(optional, present) if not there}
            left = [k for k in range(len(available)) if k not in missing]
            alone = plan_min(modules, [available[k] for k in left], goal, length, 3,
                             required=frozenset(left.index(k) for k in required))
            assert math.isnan(costs[row]) if alone is None else costs[row] == alone[1]
            priced += alone is not None and bool(missing)
    assert priced > 40


def test_subset_prices_use_the_callers_room_and_refuse_what_does_not_fit() -> None:
    planner = RoutePlanner.available([declared(Contract(("a", "b"), "c"), cost=2.0)])
    room = array("d", [9.0, 9.0])
    assert planner.subset_prices(("a", "b"), "c", [1], b"\x01\x00", [1, 1], 2, costs=room) is room
    assert room[0] == 2.0 and math.isnan(room[1])
    with pytest.raises(ValueError, match="mask"):
        planner.subset_prices(("a", "b"), "c", [1], b"\x01", [1, 1], 2)
    with pytest.raises(RuntimeError, match="Unknown"):
        planner.subset_prices(("a", "b"), "c", [1], b"\x01", [1], 2, required=frozenset({1}))
    with pytest.raises(UnsupportedContract):
        planner.subset_prices(("a", "b"), "?c", [1], b"\x01", [1], 2)


def test_a_refused_request_has_no_prices_and_leaves_the_others_theirs() -> None:
    modules = [declared(Contract(("a",), "b"), cost=3.0)]
    planner = RoutePlanner.available(modules)
    prices = planner.prices(RouteRequests([(("a",), "b"), (("a",), "?z"), (("a",), "a")]), [1, 2], 3)
    assert list(prices.ends) == [1, 2, 2, 2, 3, 4] and list(prices.costs) == [3.0, 3.0, 0.0, 0.0]
    assert prices.options(-1, -1) == prices.options(2, 1) != []
    with pytest.raises(UnsupportedContract, match="request 1"):
        prices.options(1)
    with pytest.raises(IndexError):
        prices.options(0, 2)
    # A length that is no count refuses every request, and rates must match the modules.
    assert list(planner.prices(RouteRequests([(("a",), "b")]), [1, -1], 3).statuses) == [5]
    with pytest.raises(RuntimeError, match="Price"):
        planner.prices(RouteRequests([(("a",), "b")]), [1], 3, rates=[0.1, 0.2])
    with pytest.raises(ValueError, match="negative"):
        planner.prices(RouteRequests([(("a",), "b")]), [1], 3, rates=[0.1], max_error=-1.0)
