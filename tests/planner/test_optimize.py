import random
from dataclasses import dataclass
from typing import cast

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, TypeId, elem_type, seq_type
from nca.optimize import cheapest_within, Option, plan_min, plan_pareto, slot_calls
from nca.planner import Apply, Given, Map, plan, RoutePlanner, RouteRequests, UnsupportedContract
from nca.router import infer
from reference import planning_reference, pricing_reference


@dataclass
class Stub:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("not executed")


def all_plans(modules: list[Stub], avail: tuple[TypeId, ...], t: TypeId, n: int,
              length: int, errors: dict[str, float], expected: bool = False) -> list[Option]:
    """Every searchable plan within fuel ``n``, by exhaustive enumeration."""
    if n == 0:
        return []
    if t in avail:
        return [Option(Given(t), 0.0, 0.0)]
    found: list[Option] = []
    for module in modules:
        contract = module.manifest.contract
        if contract.output != t:
            continue
        choices = [all_plans(modules, avail, i, n - 1, length, errors, expected)
                   for i in contract.inputs]
        fills = [all_plans(modules, inputs, out, n - 1, length, errors, expected)
                 for inputs, out in contract.slots]
        calls = slot_calls(module.manifest, length, expected)

        def combine(k: int, picked: list[Option]) -> None:
            if k == len(choices) + len(fills):
                args, slots = picked[:len(choices)], picked[len(choices):]
                found.append(Option(
                    Apply(module, tuple(o.plan for o in args), tuple(o.plan for o in slots)),
                    module.manifest.cost + sum(o.cost for o in args)
                    + sum(c * o.cost for c, o in zip(calls, slots)),
                    errors.get(module.manifest.ref, 0.0) + sum(o.error for o in args)
                    + sum(c * o.error for c, o in zip(calls, slots))))
                return
            for option in (choices + fills)[k]:
                combine(k + 1, [*picked, option])

        combine(0, [])
    element_goal = elem_type(t)
    if element_goal is not None:
        for a in planning_reference.elem_candidates(modules, avail):
            for body in all_plans(modules, (a,), element_goal, n - 1, length, errors, expected):
                for source in all_plans(modules, avail, seq_type(a), n - 1, length, errors,
                                        expected):
                    found.append(Option(Map(a, body.plan, source.plan),
                                        length * body.cost + source.cost,
                                        length * body.error + source.error))
    return found


def random_library(rng: random.Random) -> list[Stub]:
    types = ["a", "b", "c", "d"]
    modules = []
    for i in range(rng.randint(1, 7)):
        inputs = tuple(rng.sample(types + ["seq[a]"], rng.randint(0, 2)))
        output = rng.choice(types + ["seq[a]", "seq[b]"])
        modules.append(Stub(Manifest(f"m{i}", "1.0.0", Contract(inputs, output),
                                     cost=float(rng.randint(1, 9)))))
    return modules


def test_cost_planners_preserve_order_between_exact_and_generic_producers() -> None:
    exact = Stub(Manifest("exact", "1.0.0", Contract(("a",), "box[a]")))
    generic = Stub(Manifest("generic", "1.0.0", Contract(("?x",), "box[?x]")))
    for modules in ([exact, generic], [generic, exact]):
        result = plan_min(modules, ("a",), "box[a]", length=1, fuel=2)
        assert result is not None and isinstance(result[0], Apply)
        assert result[0].module is modules[0]
        frontier = plan_pareto(modules, ("a",), "box[a]", length=1, errors={}, fuel=2)
        assert frontier and isinstance(frontier[0].plan, Apply)
        assert frontier[0].plan.module is modules[0]


def test_plan_min_is_sound_and_optimal_against_exhaustive_search() -> None:
    rng = random.Random(0)
    for _ in range(400):
        modules = random_library(rng)
        goal = rng.choice(["b", "c", "d", "seq[b]"])
        everything = all_plans(modules, ("a",), goal, 4, 3, {})
        result = plan_min(modules, ("a",), goal, length=3, fuel=4)
        if not everything:
            assert result is None
            continue
        assert result is not None
        best, cost = result
        assert cost == min(o.cost for o in everything)
        assert infer(modules, ("a",), best) == goal
        assert any(o.plan == best and o.cost == cost for o in everything)


def test_pareto_selects_cheapest_plan_meeting_error_target() -> None:
    rng = random.Random(1)
    for _ in range(300):
        modules = random_library(rng)
        errors = {m.manifest.ref: rng.choice([0.0, 0.01, 0.05, 0.2]) for m in modules}
        goal = rng.choice(["b", "c", "seq[b]"])
        everything = all_plans(modules, ("a",), goal, 4, 3, errors)
        frontier = plan_pareto(modules, ("a",), goal, 3, errors, fuel=4)
        for target in (0.0, 0.05, 0.3, float("inf")):
            feasible = [o for o in everything if o.error <= target + 1e-12]
            chosen = cheapest_within(frontier, target + 1e-12)
            if not feasible:
                assert chosen is None
            else:
                assert chosen is not None
                assert chosen.cost == pytest.approx(min(o.cost for o in feasible))


def test_pareto_is_sound_and_covers_exhaustive_search() -> None:
    """``NCA.planPareto_sound`` and ``NCA.planPareto_cover`` on random libraries."""
    rng = random.Random(2)
    for _ in range(300):
        modules = random_library(rng)
        errors = {m.manifest.ref: rng.choice([0.0, 0.01, 0.05, 0.2]) for m in modules}
        goal = rng.choice(["b", "c", "seq[b]"])
        everything = all_plans(modules, ("a",), goal, 4, 3, errors)
        frontier = plan_pareto(modules, ("a",), goal, 3, errors, fuel=4)
        for option in frontier:
            assert infer(modules, ("a",), option.plan) == goal
            assert any(o.plan == option.plan and o.cost == pytest.approx(option.cost)
                       and o.error == pytest.approx(option.error) for o in everything)
        for option in everything:
            assert any(f.cost <= option.cost + 1e-9 and f.error <= option.error + 1e-9
                       for f in frontier)


def higher_order_library(rng: random.Random) -> list[Stub]:
    """Random libraries in which some experts have slots with call bounds."""
    types = ["a", "b", "c", "d"]
    modules = random_library(rng)
    for i in range(rng.randint(1, 3)):
        slots = tuple(((rng.choice(types),), rng.choice(types))
                      for _ in range(rng.randint(1, 2)))
        calls = tuple(Calls(rng.choice([0.5, 1.0, 2.0]), rng.choice([0.0, 1.0])) for _ in slots)
        expected = tuple(Calls(c.fixed / 2, c.per_element / 2) for c in calls)
        inputs = tuple(rng.sample(types, rng.randint(0, 1)))
        modules.insert(rng.randint(0, len(modules)), Stub(Manifest(
            f"h{i}", "1.0.0", Contract(inputs, rng.choice(types), slots),
            cost=float(rng.randint(1, 9)), calls=calls,
            expected_calls=expected if rng.random() < 0.5 else None)))
    return modules


def test_slot_planners_match_exhaustive_search() -> None:
    """``plan_min`` (worst-case and expected calls) and ``plan_pareto`` with
    higher-order experts, against enumeration (``NCA.HPlan.cost_mono``)."""
    rng = random.Random(3)
    used = 0
    for _ in range(300):
        modules = higher_order_library(rng)
        errors = {m.manifest.ref: rng.choice([0.0, 0.01, 0.05, 0.2]) for m in modules}
        goal = rng.choice(["b", "c", "d"])
        for expected in (False, True):
            everything = all_plans(modules, ("a",), goal, 4, 3, errors, expected)
            result = plan_min(modules, ("a",), goal, length=3, fuel=4, expected=expected)
            if not everything:
                assert result is None
                continue
            assert result is not None
            best, cost = result
            assert cost == pytest.approx(min(o.cost for o in everything))
            assert infer(modules, ("a",), best) == goal
            used += isinstance(best, Apply) and bool(best.slots)
            frontier = plan_pareto(modules, ("a",), goal, 3, errors, fuel=4, expected=expected)
            for option in frontier:
                assert infer(modules, ("a",), option.plan) == goal
            for option in everything:
                assert any(f.cost <= option.cost + 1e-9 and f.error <= option.error + 1e-9
                           for f in frontier)
        stable = plan(modules, ("a",), goal, fuel=4)
        assert (stable is None) == (not all_plans(modules, ("a",), goal, 4, 3, errors))
        if stable is not None:
            assert infer(modules, ("a",), stable) == goal
    assert used > 20


def test_equal_prices_deep_routes_and_rounding() -> None:
    constant = Stub(Manifest("c", "1", Contract((), "a"), cost=1.))
    cycle = Stub(Manifest("r", "1", Contract(("a",), "a"), cost=0.))
    huge = Stub(Manifest("h", "1", Contract((), "b"), cost=1e16))
    join = Stub(Manifest("j", "1", Contract(("b", "a", "a"), "c"), cost=0.))
    direct = Stub(Manifest("d", "1", Contract((), "c"), cost=1e16))
    modules = [cycle, constant, huge, join, direct]
    for fuel in range(7):
        for goal in ("a", "b", "c"):
            assert plan_min(modules, (), goal, 0, fuel) == pricing_reference.plan_min(modules, (), goal, 0, fuel)
    deep = plan_min(modules, (), "a", 0, fuel=1500)
    assert deep is not None
    node = deep[0]
    for _ in range(1499):
        assert isinstance(node, Apply) and node.module is cycle
        node = node.args[0]
    assert isinstance(node, Apply) and node.module is constant


def test_prices_with_required_positions_match_the_reference(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.planner import terms

    if native.load("planner") is None:
        pytest.skip("native planning disabled")
    # Keep the reference's order of positions independent of the native histogram.
    monkeypatch.setattr(terms, "_ASSIGNMENT_NATIVE", None)
    terms._assignment_table.cache_clear()
    rng = random.Random(803)
    available = ("a", "b", "a", "seq[a]")
    requests = [(available, goal) for goal in ("a", "b", "c", "d", "seq[b]") for _ in range(15)]
    required = [frozenset(i for i in range(4) if mask & (1 << i)) for _ in range(5) for mask in range(1, 16)]
    written = RouteRequests(requests, required)
    for sample in range(36):
        modules, expected = higher_order_library(rng), sample % 2 == 0
        prices = RoutePlanner.available(modules).prices(written, (0, 3), 4, expected=expected)
        for request, ((_, goal), places) in enumerate(zip(requests, required)):
            for query, length in enumerate((0, 3)):
                found = [option[:2] for option in prices.options(request, query)]
                reference = pricing_reference.plan_min(modules, available, goal, length, 4, expected, places)
                assert found == ([] if reference is None else [reference])
                assert all(places <= terms.uses(route, available) for route, _ in found)
    terms._assignment_table.cache_clear()


def test_required_duplicate_inputs_slots_and_maps() -> None:
    available = ("a", "a", "seq[a]", "seq[a]")
    module = Stub(Manifest("join", "1", Contract(("a", "a"), "b")))
    result = plan_min([module], available, "b", 3, required=frozenset({0, 1}))
    assert result == (Apply(module, (Given("a"), Given("a", 1))), 1.)
    assert plan_min([module], available, "b", 3, required=frozenset({0, 1, 2})) is None
    mapped = plan_min([module], available, "seq[b]", 3, required=frozenset({3}))
    assert mapped == (Map("a", Apply(module, (Given("a"), Given("a"))), Given("seq[a]", 3)), 3.)
    # A filling receives its own arguments even when the scope is identical.
    higher = Stub(Manifest("f", "1", Contract(("a",), "b", ((available, "a"),)),
                           calls=(Calls(1.),)))
    assert plan_min([higher], available, "b", 1, required=frozenset({1})) == (
        Apply(higher, (Given("a", 1),), (Given("a"),)), 1.)
    assert plan_min([higher], available, "b", 1, required=frozenset({0, 1})) is None
    assert plan_min([], available, "a", 1, required=frozenset({-1})) is None
    assert plan_min([], available, "a", 1, required=frozenset({4})) is None


def test_plans_worth_their_cost_keep_their_order_at_equal_prices() -> None:
    modules = [Stub(Manifest(str(i), "1", Contract(("a",), "b"), cost=cost))
               for i, cost in enumerate([9., 4., 4., 1., 2., 3., 2., 0., 0.])]
    rates = dict(zip((m.manifest.ref for m in modules),
                     [.5, .5, .125, .75, .625, .25, .625, None, -1.], strict=True))
    modules.append(Stub(Manifest("join", "1", Contract(("b", "b"), "c",
                        ((("a",), "b"),)), calls=(Calls(.5, .25),))))

    def rate(module: object) -> float | None:
        assert isinstance(module, Stub)
        return rates.get(module.manifest.ref, 0.)

    for length in (2, 3):
        options = pricing_reference.plan_pareto(modules, ("a", "a"), "c", length, rate, 3, required=frozenset({0, 1}))
        assert len(options) > 3
        assert plan_pareto(modules, ("a", "a"), "c", length, rate, 3, required=frozenset({0, 1})) == options


@dataclass
class Judged(Stub):
    """An expert that says itself what its slots come to: the second runs only where the first is unsure."""

    share: float = 0.
    asked: int = 0

    def assess(self, fillings: tuple[Option, ...]) -> tuple[float, float]:
        self.asked += 1
        if not fillings:
            return 3., self.share
        first, *others = fillings
        return (first.cost + self.share * sum(option.cost for option in others),
                max([first.error * self.share, *(option.error for option in others)]))


def test_an_expert_may_say_what_its_slots_come_to() -> None:
    module = Judged(Manifest("custom", "1", Contract((), "a"), cost=1.), .5)
    assert plan_pareto([module], (), "a", 2, {}) == [Option(Apply(module, ()), 4., .5)]
    # The cheapest plan alone goes by the calls that a manifest declares.
    assert plan_min([module], (), "a", 2) == (Apply(module, ()), 1.)
    rng, through, asked = random.Random(29), 0, 0
    for _ in range(1000):
        modules = [Judged(m.manifest, rng.random()) if m.manifest.contract.slots and rng.random() < .8 else m
                   for m in higher_order_library(rng)]
        errors = {m.manifest.ref: rng.choice((0., .05, .1, .3)) for m in modules}
        goal, length, expected = rng.choice("abcd"), rng.choice((1, 3)), rng.random() < .5
        found = plan_pareto(modules, ("a",), goal, length, errors, 4, expected)
        asked += sum(m.asked for m in modules if isinstance(m, Judged))
        assert found == pricing_reference.plan_pareto(modules, ("a",), goal, length, errors, 4, expected)
        through += sum(isinstance(option.plan, Apply) and isinstance(option.plan.module, Judged) for option in found)
    assert through > 40 and asked > 150


def test_what_goes_wrong_in_an_assessment_reaches_the_caller() -> None:
    class Failing(Stub):
        def assess(self, fillings: tuple[Option, ...]) -> tuple[float, float]:
            raise LookupError("no calibration")

    class Endless(Stub):
        def assess(self, fillings: tuple[Option, ...]) -> tuple[float, float]:
            return float("inf"), 0.

    manifest = Manifest("custom", "1", Contract((), "a"))
    with pytest.raises(LookupError, match="no calibration"):
        plan_pareto([Failing(manifest)], (), "a", 2, {})
    with pytest.raises(UnsupportedContract, match="a price"):
        plan_pareto([Endless(manifest)], (), "a", 2, {})


def test_prices_follow_a_slot_charge_that_changes() -> None:
    # Untyped callers can supply a mutable list despite the tuple annotation.
    charges = [Calls(2.)]
    source = Stub(Manifest("source", "1", Contract((), "a")))
    owner = Stub(Manifest("owner", "1", Contract((), "b", (((), "a"),)),
                          calls=cast(tuple[Calls, ...], charges)))
    for price in (2., 2., 4., 5.):
        charges[0] = Calls(price)
        found = plan_min([source, owner], (), "b", 1)
        assert found is not None and found[1] == price + 1.
