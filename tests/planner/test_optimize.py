import random
from dataclasses import dataclass

import pytest

from nca.abi import Calls, Contract, Manifest, TypeId, elem_type, seq_type
from nca.optimize import Option, cheapest_within, plan_min, plan_pareto, slot_calls
from nca.planner import Apply, Given, Map, elem_candidates, plan
from nca.router import infer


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
        for a in elem_candidates(modules, avail):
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


def test_prepared_search_matches_recursive_trees() -> None:
    from nca import native
    from nca.optimize import GroundPlanner, _reference_min

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    rng = random.Random(931)
    goals = ("a", "b", "c", "d", "seq[b]", "seq[seq[c]]")
    available = ("a", "seq[a]", "seq[seq[a]]")
    for _ in range(80):
        modules = higher_order_library(rng)
        for expected in (False, True):
            planner = GroundPlanner(modules, available, goals=goals, expected=expected)
            fuel = rng.randrange(6)
            lengths = (0, 1, 7)
            plans = planner.solve(lengths, fuel=fuel)
            for goal in goals:
                for query, length in enumerate(lengths):
                    reference = _reference_min(modules, available, goal, length, fuel, expected)
                    assert plans.result(query, goal) == reference
                    assert planner.minimum(goal, length, fuel=fuel) == reference


def test_ground_depth_ties_and_rounding() -> None:
    from nca import native
    from nca.optimize import GroundPlanner, _reference_min

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    constant = Stub(Manifest("c", "1", Contract((), "a"), cost=1.))
    cycle = Stub(Manifest("r", "1", Contract(("a",), "a"), cost=0.))
    huge = Stub(Manifest("h", "1", Contract((), "b"), cost=1e16))
    join = Stub(Manifest("j", "1", Contract(("b", "a", "a"), "c"), cost=0.))
    direct = Stub(Manifest("d", "1", Contract((), "c"), cost=1e16))
    modules = [cycle, constant, huge, join, direct]
    planner = GroundPlanner(modules, ())
    for fuel in range(7):
        plans = planner.solve([0], fuel=fuel)
        for goal in ("a", "b", "c"):
            assert plans.result(0, goal) == _reference_min(modules, (), goal, 0, fuel)
    deep = planner.solve([0], fuel=1500).result(0, "a")
    assert deep is not None
    node = deep[0]
    for _ in range(1499):
        assert isinstance(node, Apply) and node.module is cycle
        node = node.args[0]
    assert isinstance(node, Apply) and node.module is constant


def test_ground_validation_and_refresh() -> None:
    from array import array

    from nca import native
    from nca.optimize import GroundPlanner

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planning disabled")
    planner = GroundPlanner([], ("a",), goals=("b",))
    plans = planner.solve([1])
    assert list(plans.costs("a")) == [0.]
    assert list(plans.costs("b")) == [-1.]
    assert plans.costs("a").readonly
    assert not planner.solve([]).costs("b")
    assert planner.minimum("a", 1, fuel=0) is None
    assert planner.minimum("b", 1) is None
    with pytest.raises(kernel.PlanningError):
        planner.minimum("a", -1)
    for target, cells in [(-1, 2), (2, 2), (0, 0), (0, 1), (0, 4)]:
        with pytest.raises(kernel.PlanningError):
            kernel.minimum([], [1, 0], [], [], [], [], [], [], [], target, 1, 1, True,
                           array("d", [0., 0.]), array("q", [0]) * cells)
    with pytest.raises(IndexError):
        plans.result(-1, "b")
    for bad in ([], [1, 2], [-1]):
        with pytest.raises(kernel.PlanningError):
            plans.refresh(bad)
        with pytest.raises(RuntimeError, match="invalid planning batch"):
            plans.result(0, "a")
        plans.refresh([7])
        assert plans.result(0, "a") == (Given("a"), 0.)
    with pytest.raises(ValueError, match="ground"):
        GroundPlanner([Stub(Manifest("f", "1", Contract(("?x",), "a")))], ())
    for target, split, end, source, price in [
            (2, 0, 1, 0, 0.), (1, -1, 1, 0, 1.), (1, 1, 0, 0, 1.),
            (1, 1, 2, 0, 1.), (1, 1, 1, -1, 1.), (1, 0, 1, 1, float("nan")),
            (1, 0, 1, 0, float("inf")), (1, 0, 1, 1, -1.)]:
        costs = array("d", [8., 9.])
        choices = array("q", [8, 9])
        with pytest.raises(kernel.PlanningError):
            kernel.solve(b"\1\0", [target], [split], [end], [source], [price], [0.], [0.],
                         [1], 1, True, costs, choices)
        assert list(costs) == list(choices) == [8, 9]


@pytest.mark.parametrize("compensated", [False, True])
def test_native_pricing_preserves_slot_and_argument_semantics(compensated: bool) -> None:
    from array import array

    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planning disabled")
    # The two unit charges disappear when added separately at this magnitude.
    large = float(2**53)
    total = large + 2 if compensated else large
    costs = array("d", [-9.]) * 16
    choices = array("q", [-9]) * 32
    # Rows 3 and 4 sum identical dependencies as slots and arguments.
    # Row 5 mixes both. Rows 6 and 7 have zero-weight slots, of which
    # only the latter has a reachable dependency. Vertex 2 has no producer.
    kernel.solve(bytes(8), [0, 1, 3, 4, 5, 6, 7], [0, 0, 3, 3, 7, 9, 10],
                 [0, 0, 3, 6, 8, 9, 10], [0, 1, 1, 0, 1, 1, 1, 1, 2, 1],
                 [large, 1., 0., 0., 0., 0., 0.], [1., 1., 1., 0., 0., 0., 2., 0., 0., 0.],
                 [0.] * 6 + [3., 0., 0., 0.], [0, 4], 2, compensated, costs, choices)
    for row, mixed in enumerate((3., 15.)):
        assert list(costs[8 * row:8 * (row + 1)]) == [large, 1., -1., total, total, mixed, -1., 0.]
        start = 16 * row + 8
        assert list(choices[start:start + 8]) == [0, 1, -1, 2, 3, 4, -1, 6]


def test_position_obligations_match_reference(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca import native
    from nca.optimize import GroundPlanner, _reference_min
    from nca.planner import terms

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    # Keep the order oracle independent of the shared Elisa histogram.
    monkeypatch.setattr(terms, "_ASSIGNMENT_NATIVE", None)
    terms._assignment_table.cache_clear()
    rng = random.Random(803)
    goals = ("a", "b", "c", "d", "seq[b]")
    available = ("a", "b", "a", "seq[a]")
    for sample in range(36):
        modules = higher_order_library(rng)
        for mask in range(1, 16):
            required = frozenset(i for i in range(4) if mask & (1 << i))
            expected = sample % 2 == 0
            planner = GroundPlanner(modules, available, goals=goals, expected=expected,
                                    required=required)
            plans = planner.solve((0, 3), fuel=4)
            for goal in goals:
                for query, length in enumerate((0, 3)):
                    result = plans.result(query, goal)
                    assert result == _reference_min(modules, available, goal, length, 4,
                                                    expected, required)
                    if result:
                        assert required <= terms.uses(result[0], available)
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


def test_position_expansion_resources() -> None:
    from nca import native
    from nca.optimize import GroundPlanner

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planning disabled")
    join = Stub(Manifest("join", "1", Contract(("a", "a"), "b")))
    # Two bytes for vertices, two 40-byte rules, four 24-byte dependencies.
    with pytest.raises(MemoryError, match="max_expansion_bytes"):
        GroundPlanner([join], ("a",), required=frozenset({0}), max_expansion_bytes=177)
    planner = GroundPlanner([join], ("a",), required=frozenset({0}), max_expansion_bytes=178)
    assert planner.solve([0]).cost(0, "b") == 1.
    available = ("a",) * 10000
    assert GroundPlanner([], available, required=frozenset({9999})).solve([0]).result(
        0, "a") == (Given("a", 9999), 0.)
    many = frozenset(range(len(available)))
    assert GroundPlanner([], available, required=many).solve([0]).result(0, "a") is None
    with pytest.raises(MemoryError):
        GroundPlanner([join], available, required=many)
    with pytest.raises(kernel.PlanningError):
        kernel.size(1, 63, [0], [0], [2], 2**63 - 1)
    with pytest.raises(kernel.PlanningError):
        kernel.size(1, 1, [0], [0], [2**63 - 1], 2**63 - 1)
    with pytest.raises(kernel.PlanningError):
        kernel.size(1, 1, [0], [-1], [2], 256)


def test_invalid_expansion_leaves_buffers_untouched() -> None:
    from array import array

    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planning disabled")
    base = dict(vertices=2, rules=1, ports=1)
    for source, capacity in ((1, 3), (0, 2)):
        # An ordinary root argument must stay in root scope. Otherwise
        # the second case is valid except for a missing destination byte.
        given = bytearray([1] * capacity)
        buffers = [array("q", pair) for pair in ([0, 8], [0, 8], [1, 8], [source, 8])]
        coefficients = [array("d", [1., 8.]) for _ in range(3)]
        origins = array("q", [8])
        workspace: tuple[bytearray | array[int] | array[float], ...] = (given, *buffers, *coefficients, origins)
        before = tuple(map(bytes, workspace))
        with pytest.raises(kernel.PlanningError):
            kernel.expand(1, [0], base, *workspace)
        assert tuple(map(bytes, workspace)) == before


def test_cost_only_batches_match_every_depth_without_decision_storage() -> None:
    from nca import native
    from nca.optimize import GroundPlanner

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planning disabled")
    rng = random.Random(71)
    goals = ("a", "b", "c", "d", "seq[b]")
    for required in (frozenset(), frozenset({0, 1})):
        planner = GroundPlanner(higher_order_library(rng), ("a", "a", "seq[a]"),
                                goals=goals, required=required)
        for fuel in (0, 1, 2, 3, 4, 9):
            prices = planner.solve([0, 3], fuel=fuel, retain_plans=False)
            assert not prices._choices
            with pytest.raises(RuntimeError, match="cost-only"):
                prices.result(0, "a")
            for lengths in ([0, 3], [2, 1]):
                prices.refresh(lengths)
                full = planner.solve(lengths, fuel=fuel)
                for goal in goals:
                    assert prices.costs(goal) == full.costs(goal)
            with pytest.raises(kernel.PlanningError) as failure:
                prices.refresh([0])
            assert failure.value.code == 2
            with pytest.raises(RuntimeError, match="invalid planning batch"):
                prices.cost(0, "a")
        assert not planner.solve([], retain_plans=False).costs("a")


def test_native_frontiers_match_recursive_options() -> None:
    from nca import native
    from nca.optimize import GroundPlanner, _reference_pareto

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    rng = random.Random(3105)
    available = ("a", "a", "seq[a]")
    for sample in range(120):
        modules = higher_order_library(rng)
        errors = {m.manifest.ref: rng.choice([0., .01, .05, .125, .3]) for m in modules}
        required = frozenset(i for i in range(3) if sample & (1 << i))
        expected = sample % 3 == 1
        goal = rng.choice(("a", "b", "c", "d", "seq[b]"))
        limit = rng.choice([0., .05, .25, .75])
        planner = GroundPlanner(modules, available, goals=(goal,), expected=expected,
                                required=required)
        batch = planner.frontiers([0, 1, 3], goal, errors, fuel=4, max_error=limit)
        for query, length in enumerate((0, 1, 3)):
            reference = _reference_pareto(modules, available, goal, length, errors, 4,
                                          expected, required)
            assert batch.result(query) == reference
            selected = cheapest_within(reference, limit)
            assert batch.prices()[query] == (-1. if selected is None else selected.cost)


def test_native_frontier_products_pruning_and_equal_prices() -> None:
    from nca import native
    from nca.optimize import GroundPlanner, _reference_pareto

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    modules = [Stub(Manifest(str(i), "1", Contract(("a",), "b"), cost=cost))
               for i, cost in enumerate([9., 4., 4., 1., 2., 3., 2., 0.])]
    rates = dict(zip((m.manifest.ref for m in modules),
                     [.5, .5, .125, .75, .625, .25, .625, None], strict=True))
    modules.append(Stub(Manifest("join", "1", Contract(("b", "b"), "c",
                        ((("a",), "b"),)), calls=(Calls(.5, .25),))))

    def rate(module: object) -> float | None:
        assert isinstance(module, Stub)
        return rates.get(module.manifest.ref, 0.)

    available = ("a", "a")
    required = frozenset({0, 1})
    planner = GroundPlanner(modules, available, required=required)
    front = planner.frontiers([2, 3], "c", rate, fuel=3, max_error=.375)
    for i, length in enumerate((2, 3)):
        options = _reference_pareto(modules, available, "c", length, rate, 3, False, required)
        assert len(options) > 3
        assert front.result(i) == options
        assert plan_pareto(modules, available, "c", length, rate, 3, required=required) == options
    assert list(front.prices()) == [13., -1.]
    assert front.prices().readonly
    front.refresh([3, 2])
    assert list(front.prices()) == [-1., 13.]


def test_frontier_workspace_and_failed_refresh() -> None:
    from nca import native
    from nca.optimize import GroundPlanner

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planning disabled")
    modules = [Stub(Manifest(str(i), "1", Contract((), "a"), cost=float(20 - i)))
               for i in range(20)]
    planner = GroundPlanner(modules, ())
    with pytest.raises(MemoryError, match="max_workspace_bytes"):
        planner.frontiers([0], "a", {}, fuel=1, max_workspace_bytes=20 * 56 - 1)
    batch = planner.frontiers([0], "a", {}, fuel=1, max_workspace_bytes=20 * 56)
    assert batch.result(0) == [Option(Apply(modules[-1], ()), 1., 0.)]
    with pytest.raises(IndexError):
        batch.result(-1)
    for bad in ([], [0, 1], [-1]):
        with pytest.raises(kernel.PlanningError):
            batch.refresh(bad)
        with pytest.raises(RuntimeError, match="invalid frontier"):
            batch.prices()
        with pytest.raises(RuntimeError, match="invalid frontier"):
            batch.result(0)
        batch.refresh([0])
        assert list(batch.prices()) == [1.]
    assert planner.frontiers([1], "a", {}, fuel=0, max_workspace_bytes=0).result(0) == []
    assert not planner.frontiers([], "a", {}).prices()
    for error in (-1., float("inf"), float("nan")):
        with pytest.raises(ValueError):
            planner.frontiers([0], "a", {modules[0].manifest.ref: error})


def test_custom_assessment_is_never_silently_treated_as_additive() -> None:
    import os
    from contextlib import nullcontext

    from nca import native
    from nca.optimize import GroundPlanner

    class Custom(Stub):
        def assess(self, fillings: tuple[Option, ...]) -> tuple[float, float]:
            return 3., .5

    module = Custom(Manifest("custom", "1", Contract((), "a"), cost=1.))
    with (nullcontext() if os.getenv("NCA_NATIVE") == "0"
          else pytest.warns(RuntimeWarning, match="Python search")):
        assert plan_pareto([module], (), "a", 2, {}) == [Option(Apply(module, ()), 4., .5)]
    if native.load("planning") is not None:
        with pytest.raises(ValueError, match="additive"):
            GroundPlanner([module], ()).frontiers([2], "a", {})


def test_ground_registration_preserves_module_order_and_slot_boundaries() -> None:
    from nca import native
    from nca.optimize import GroundPlanner

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    producer = Stub(Manifest("producer", "1", Contract(("a",), "b")))
    owner = Stub(Manifest("owner", "1", Contract(("c",), "d", ((("a",), "b"),)),
                          calls=(Calls(1.),)))
    modules = [producer, owner]
    planner = GroundPlanner(modules, ("c",))
    modules.clear()
    route = Apply(owner, (Given("c"),), (Apply(producer, (Given("a"),)),))
    assert planner.solve([1]).result(0, "d") == (route, 2.)
    assert planner.stable("d") == (2, 3, route)
    assert planner.risk_modules == (producer, owner)
    owner.manifest = Manifest("owner", "2", Contract(("c",), "d"), cost=3.)
    assert plan_min([producer, owner], ("c",), "d", 1) == (Apply(owner, (Given("c"),)), 3.)


def test_minimum_extracts_the_first_equal_cost_rule_in_schedule_order() -> None:
    from array import array

    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planning disabled")
    for schedule, winner in [([], 0), ([1, 0], 1)]:
        costs = array("d", [-1.])
        choices = array("q", [-1])
        records = kernel.minimum(schedule, [0], [0, 0], [0, 0], [0, 0], [], [1., 1.],
                                 [], [], 0, 1, 1, True, costs, choices)
        assert records == [winner, 0, 0, -1, 0]
        assert costs[0] == 1.
        assert choices[0] == winner


def test_repeated_registration_keeps_private_columns_and_current_experts() -> None:
    from nca import native
    from nca.optimize import GroundPlanner

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    source = Stub(Manifest("source", "1", Contract(("a",), "b"), cost=2.))
    owner = Stub(Manifest("owner", "1", Contract((), "c", ((("a",), "b"),)),
                          calls=(Calls(3.),), expected_calls=(Calls(1.),)))
    modules = [owner, source]
    for _ in range(3):
        planner = GroundPlanner(modules, ())
        assert planner.minimum("c", 1) == (Apply(owner, (), (Apply(source, (Given("a"),)),)), 7.)
        planner._prices[0] = 123.
    replacement = Stub(owner.manifest)
    modules[0] = replacement
    result = GroundPlanner(modules, ()).minimum("c", 1)
    assert result is not None and isinstance(result[0], Apply)
    assert result[0].module is replacement and result[1] == 7.
    for _ in range(3):
        assert GroundPlanner(modules, (), expected=True).solve([1]).cost(0, "c") == 3.
    assert GroundPlanner(modules, ("b",), goals=("d",)).solve([1]).cost(0, "c") == 7.
    modules.reverse()
    assert GroundPlanner(modules, ()).solve([1]).cost(0, "c") == 7.
    source.manifest = Manifest("source", "1", Contract(("a",), "b"), cost=4.)
    assert GroundPlanner(modules, ()).solve([1]).cost(0, "c") == 13.


def test_registration_rechecks_mutable_slot_charges() -> None:
    from typing import cast

    from nca import native
    from nca.optimize import GroundPlanner

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    # Untyped callers can supply a mutable list despite the tuple annotation.
    charges = [Calls(2.)]
    source = Stub(Manifest("source", "1", Contract((), "a")))
    owner = Stub(Manifest("owner", "1", Contract((), "b", (((), "a"),)),
                          calls=cast(tuple[Calls, ...], charges)))
    for price in (2., 2., 4., 5.):
        charges[0] = Calls(price)
        assert GroundPlanner([source, owner], ()).solve([1]).cost(0, "b") == price + 1.


def test_ground_layout_reuse_isolates_positions_and_tracks_goal_changes() -> None:
    from nca import native
    from nca.optimize import GroundPlanner, _reference_min

    if native.load("planning") is None:
        pytest.skip("native planning disabled")
    modules = [Stub(Manifest("pair", "1", Contract(("a", "a"), "b"))),
               Stub(Manifest("wrap", "1", Contract((), "c", ((("a", "a"), "b"),)),
                             calls=(Calls(1.),)))]
    available = ["a", "a", "seq[a]"]
    goals = ["seq[b]"]
    for position in (0, 1, 0, 1):
        required = frozenset({position})
        planner = GroundPlanner(modules, available, goals=goals, required=required)
        for goal in ("b", "c", "seq[b]"):
            assert planner.minimum(goal, 2, fuel=3) == _reference_min(
                modules, available, goal, 2, 3, required=required)
        planner._targets.clear()
        planner._scope_givens[0][0] = -1
        planner._scope_givens[1][0] = -1
    goals[0] = "seq[c]"
    assert GroundPlanner(modules, available, goals=goals).minimum("seq[c]", 2, fuel=4) == (
        _reference_min(modules, available, "seq[c]", 2, 4))
    available[:] = ["c"]
    assert GroundPlanner(modules, available, goals=goals).minimum("c", 2) == (Given("c"), 0.)


def test_ground_registration_reads_each_manifest_once() -> None:
    from nca import native
    from nca.optimize import GroundPlanner

    if native.load("planning") is None:
        pytest.skip("native planning disabled")

    class Provider:
        def __init__(self, manifest: Manifest) -> None:
            self._manifest = manifest
            self.reads = 0

        @property
        def manifest(self) -> Manifest:
            self.reads += 1
            return self._manifest

        @manifest.setter
        def manifest(self, value: Manifest) -> None:
            self._manifest = value

        def invoke(self) -> None:
            raise AssertionError("planning cannot execute an expert")

    provider = Provider(Manifest("source", "1", Contract((), "a")))
    for _ in range(3):
        GroundPlanner([provider], ())
    assert provider.reads == 3
