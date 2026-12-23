"""Native instantiation of generic declarations."""

from array import array
from dataclasses import dataclass
from functools import partial
from random import Random

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.optimize import GroundPlanner, _reference_min, _reference_pareto, plan_min, plan_pareto
from nca.planner import Apply, Given, _plan, _shallow
from nca.index import ProducerIndex
from nca.router import infer
from nca.planner.witnesses import WitnessBatch

pytestmark = pytest.mark.skipif(native.load("planning") is None, reason="native planner disabled")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot execute an expert")


def test_joined_installation_keeps_request_types_and_prices_independent() -> None:
    contract = Contract(("left[?item]", "right[?item]"), "goal")
    original = Declaration(Manifest("original", "1", contract, 2.))
    replacement = Declaration(Manifest("replacement", "1", contract, 7.))
    root = ("left[first]", "right[first]")
    other_root = ("left[second]", "right[second]")
    first = GroundPlanner((original,), root, goals=("goal",), specialization_fuel=2)
    second = GroundPlanner((replacement,), other_root, goals=("goal",), specialization_fuel=2)

    assert second.solve([1], fuel=2).result(0, "goal") == _reference_min(
        (replacement,), other_root, "goal", 1, 2)
    assert first.solve([1], fuel=2).result(0, "goal") == _reference_min(
        (original,), root, "goal", 1, 2)


def test_grounding_registration_rechecks_mutable_input_patterns() -> None:
    from nca.planner.specialize import supported_instances

    inputs = ["pair[?source,?result]"]
    # Unchecked callers can pass a list through the Python API.
    contract = Contract(inputs, "box[?result]")  # type: ignore[arg-type]
    modules = (Declaration(Manifest("producer", "1", contract)),)
    assert supported_instances(modules, ("pair[a,b]",), ("box[b]",))
    inputs[0] = "left[?source]"
    assert not supported_instances(modules, ("left[a]",), ("box[b]",))


def test_specialization_rechecks_mutable_expected_slot_charges() -> None:
    from typing import cast

    from nca.planner.specialize import UnsupportedContract

    charges = [Calls(2.)]
    member = Declaration(Manifest("member", "1", Contract(("?item",), "box[?item]")))
    contract = Contract(("seed[?item]",), "result", ((("seed[?item]",), "box[seed[?item]]"),))
    owner = Declaration(Manifest("owner", "1", contract, calls=(Calls(1.),),
                                 expected_calls=cast(tuple[Calls, ...], charges)))
    modules = (member, owner)

    def planner(item: str, *, expected: bool) -> GroundPlanner:
        return GroundPlanner(modules, (f"seed[{item}]",), goals=("result",),
                             specialization_fuel=3, expected=expected)

    assert planner("left", expected=False).solve([1], fuel=3).cost(0, "result") == 2.
    assert planner("right", expected=True).solve([1], fuel=3).cost(0, "result") == 3.
    charges[:] = []
    unpriced = planner("left", expected=True)
    assert unpriced.shallow("result", fuel=3) is not None
    with pytest.raises(UnsupportedContract, match="priced"):
        unpriced.solve([1], fuel=3)
    charges[:] = [Calls(5.)]
    assert planner("right", expected=True).solve([1], fuel=3).cost(0, "result") == 6.


def test_instances_match_both_search_oracles() -> None:
    rng = Random(1703)
    templates = [
        Contract(("?a",), "pair[?a,?a]"),
        Contract(("pair[?a,?b]",), "pair[?b,?a]"),
        Contract(("?x",), "box[?x]"),
        Contract(("?x", "?y"), "pair[?x,?y]"),
        Contract(("box[?a]",), "?a"),
        Contract(("?x",), "box[?x]", ((("?x",), "pair[?x,?x]"),)),
        Contract((), "box[?x]"),
        Contract(("a",), "pair[a,b]"),
        Contract(("b",), "a"),
    ]
    goals = ("a", "box[a]", "pair[a,b]", "pair[b,a]", "pair[box[b],box[a]]",
             "pair[a,b,c]", "pair[pair[a,b],pair[a,b]]")
    available = ("a", "b", "a")
    for trial in range(32):
        modules: list[Module] = []
        for index, contract in enumerate(rng.sample(templates, 6)):
            calls = (Calls(1., .5),) if contract.slots else ()
            modules.append(Declaration(Manifest(str(index), "1", contract,
                                       rng.choice((0., 1., 2.)), calls)))
        errors = {m.manifest.ref: rng.choice((0., .01, .05)) for m in modules}
        required = frozenset(i for i in range(3) if trial & (1 << i))
        planner = GroundPlanner(modules, available, goals=goals, specialization_fuel=4,
                                required=required)
        for fuel in (1, 3, 4):
            plans = planner.solve([0, 2], fuel=fuel)
            for goal in goals:
                fronts = planner.frontiers([0, 2], goal, errors, fuel=fuel)
                for query, length in enumerate((0, 2)):
                    result = plans.result(query, goal)
                    assert result == _reference_min(modules, available, goal, length, fuel,
                                                    required=required)
                    if result:
                        assert infer(modules, available, result[0]) == goal
                    assert fronts.result(query) == _reference_pareto(
                        modules, available, goal, length, errors, fuel, required=required)


def test_map_body_and_source_with_ground_sequence_outputs() -> None:
    modules = [Declaration(Manifest("wrap", "1", Contract(("?x",), "box[?x]"))),
               Declaration(Manifest("source", "1", Contract(("a",), "seq[b]")))]
    for available in (("a",), ("seq[b]",)):
        goal = "seq[box[b]]"
        required = frozenset({0})
        result = plan_min(modules, available, goal, 3, required=required)
        assert result is not None
        assert result == _reference_min(modules, available, goal, 3, 8, required=required)
        assert plan_pareto(modules, available, goal, 3, {}, required=required) == (
            _reference_pareto(modules, available, goal, 3, {}, required=required))


def test_specialization_limits_are_enforced_before_search() -> None:
    module = Declaration(Manifest("open", "1", Contract(("box[?x]",), "?x")))
    available = ("box[box[a]]",)
    with pytest.raises(ValueError, match="specialization_fuel"):
        GroundPlanner([module], available, goals=("a",))
    planner = GroundPlanner([module], available, goals=("a",), specialization_fuel=3)
    assert planner.solve([1], fuel=2).result(0, "a") is None
    answer = planner.solve([1], fuel=3)
    assert answer.result(0, "a") == (
        Apply(module, (Apply(module, (Given(available[0]),), (), (("x", "box[a]"),)),),
              (), (("x", "a"),)), 2.)
    with pytest.raises(KeyError):
        answer.cost(0, "box[a]")
    with pytest.raises(ValueError, match="specialization_fuel"):
        planner.solve([1], fuel=4)
    with pytest.raises(ValueError, match="specialization_fuel"):
        planner.frontiers([1], "a", {}, fuel=4)
    with pytest.raises(MemoryError, match="max_specialization_bytes"):
        GroundPlanner([module], available, goals=("a",), specialization_fuel=10, max_specialization_bytes=128)
    sources = GroundPlanner([module], ("seq[a]",), goals=("seq[b]", "seq[a]"), specialization_fuel=3)
    for goal in ("seq[b]", "seq[a]"):
        assert sources.shallow(goal, fuel=3) == _shallow(ProducerIndex([module]), 1, ("seq[a]",),
                                                         goal, 3)
    missing = GroundPlanner([module], ("seq[a]",), goals=("seq[b]",), specialization_fuel=3)
    assert missing.shallow("seq[b]", fuel=3) is None


def test_native_prefix_program_validation() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for program, ends, goals in [
            ([1], [1], [0]), ([2], [1], [0]), ([0, -1], [2], [0]),
            ([-2], [1], [0]), ([0], [2], [0]), ([0], [-1], [0]),
            ([0], [1], [1]), ([0], [1], [-1]), ([0], [1], [2]),
            ([0, -2**63], [2], [0]), ([0, 1], [1, 2], [0])]:
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.specialize([0, 1], program, ends, goals, 1,
                              array("q", [0]) * 16, array("q", [0]) * 16)
        assert failure.value.code == 1


def test_free_join_preserves_order_depth_and_required_positions() -> None:
    rng = Random(524)
    patterns = (("x[?a]", "y[?a]"), ("x[?a]", "x[?b]", "pair[?a,?b]"),
                ("pair[?a,?a]",), ("?a", "y[?a]"), ("z[?a]",), ("?a",))
    available = ("x[b]", "x[a]", "x[b]", "a")
    for trial in range(36):
        rules = [(("a",), "y[a]"), ((), "y[b]"), (("absent",), "x[c]"),
                 ((), "pair[b,a]"), (("y[a]",), "pair[a,a]"),
                 (rng.choice(patterns), "z[a]"), (rng.choice(patterns), "z[b]"),
                 (patterns[trial % len(patterns)], "goal")]
        rng.shuffle(rules)
        modules: list[Module] = [
            Declaration(Manifest(str(i), "1", Contract(args, target), rng.choice((0., 1.))))
            for i, (args, target) in enumerate(rules)]
        errors = {m.manifest.ref: rng.choice((0., .125, .25)) for m in modules}
        required = (frozenset[int](), frozenset({2}), frozenset({0, 1}))[trial // 6 % 3]
        planner = GroundPlanner(modules, available, goals=("goal",), specialization_fuel=4,
                                required=required)
        for fuel in (1, 2, 3, 4):
            if not required:
                assert planner.shallow("goal", fuel=fuel) == _shallow(
                    ProducerIndex(modules), len(modules), available, "goal", fuel)
            plans = planner.solve([2], fuel=fuel)
            fronts = planner.frontiers([2], "goal", errors, fuel=fuel)
            assert plans.result(0, "goal") == _reference_min(
                modules, available, "goal", 2, fuel, required=required)
            assert fronts.result(0) == _reference_pareto(
                modules, available, "goal", 2, errors, fuel, required=required)


def test_free_join_depth_dependent_order_and_exhaustion() -> None:
    modules = [Declaration(Manifest(str(i), "1", Contract(args, output))) for i, (args, output)
               in enumerate([(("x[?a]",), "goal"), (("b",), "x[a]"), ((), "x[b]"),
                             ((), "x[a]"), ((), "b")])]
    modules[1] = Declaration(Manifest("early", "1", Contract(("b",), "x[a]"), 0.))
    planner = GroundPlanner(modules, (), goals=("goal",), specialization_fuel=10)
    for fuel, expected in ((2, "b"), (3, "a"), (10, "a")):
        result = planner.solve([1], fuel=fuel).result(0, "goal")
        assert result == _reference_min(modules, (), "goal", 1, fuel)
        assert result is not None and isinstance(result[0], Apply)
        assert result[0].binding == (("a", expected),)
        assert planner.frontiers([1], "goal", {}, fuel=fuel).result(0) == _reference_pareto(
            modules, (), "goal", 1, {}, fuel)
    limited = partial(GroundPlanner, modules[:1], ("x[a]",), goals=("goal",), specialization_fuel=8)
    assert limited(max_specialization_bytes=80).minimum("goal", 1, fuel=8)
    with pytest.raises(MemoryError, match="max_specialization_bytes"):
        limited(max_specialization_bytes=79)
    kernel = native.load("planning")
    assert kernel is not None
    for program, ends, available in [
            ([-1], [1], []), ([0, -2], [2], []), ([0, 1], [2], []),
            ([0], [1], [-1]), ([0], [1], [1]), ([0], [0, 1], [])]:
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.join([0, 1], program, ends, available,
                        array("q", [0]) * 16, array("q", [0]) * 16)
        assert failure.value.code == 1


def test_changing_givens_price_all_subsets_without_stale_rules() -> None:
    modules = [
        Declaration(Manifest("join", "1", Contract(("x[?a]", "y[?a]"), "goal"), 2.)),
        Declaration(Manifest("make", "1", Contract(("a",), "y[b]"), 3.)),
        Declaration(Manifest("fallback", "1", Contract(("b",), "goal"), 7.)),
    ]
    available = ("a", "b", "x[a]", "x[b]", "y[a]", "goal")
    planner = GroundPlanner(modules, available, goals=("goal",), specialization_fuel=4)
    rows = [bytes((bits >> i) & 1 for i in range(len(available))) for bits in range(64)]
    lengths = array("q", range(len(rows)))
    for fuel in range(5):
        expected = array("d")
        for length, row in enumerate(rows):
            scope = tuple(t for t, enabled in zip(available, row, strict=True) if enabled)
            answer = _reference_min(modules, scope, "goal", length, fuel)
            expected.append(-1. if answer is None else answer[1])
        assert planner.scoped_prices(b"".join(rows), lengths, "goal", fuel=fuel) == expected
        assert planner.scoped_prices(bytes(range(64)), lengths, "goal", fuel=fuel, packed=True) == expected
    assert planner.solve([1], fuel=1).cost(0, "goal") == 0.


def test_scoped_prices_preserve_fixed_slot_inputs_and_validate_rows() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    module = Declaration(Manifest("call", "1", Contract(("a",), "b", ((("c",), "d"),)),
                                  1., (Calls(0., 2.),)))
    fill = Declaration(Manifest("fill", "1", Contract(("c",), "d"), 3.))
    planner = GroundPlanner([module, fill], ("a",))
    for masks, lengths in [(b"", [1]), (b"\1\2", [1, 2]), (b"\1", [-1])]:
        with pytest.raises(kernel.PlanningError):
            planner.scoped_prices(masks, lengths, "b")
    assert planner.scoped_prices(memoryview(b"\1\0\1"), [1, 2, 3], "b") == array("d", [7., -1., 19.])
    assert planner.scoped_prices(b"", [], "b") == array("d")
    for other in (GroundPlanner([module], ("c",)), GroundPlanner([], ("a", "a")),
                  GroundPlanner([], ("seq[a]",)), GroundPlanner([], ("a",), required=frozenset({0}))):
        with pytest.raises(ValueError, match="independent"):
            other.scoped_prices(b"\1", [1], "a")


@pytest.mark.parametrize("packed", [False, True])
def test_bound_scope_prices_reuse_storage_and_revalidate_inputs(packed: bool) -> None:
    kernel = native.load("planning")
    assert kernel is not None
    module = Declaration(Manifest("call", "1", Contract(("a",), "b", ((("c",), "d"),)),
                                  1., (Calls(0., 2.),)))
    fill = Declaration(Manifest("fill", "1", Contract(("c",), "d"), 3.))
    planner = GroundPlanner([module, fill], ("a",))
    masks = bytearray([1, 0, 1])
    lengths = array("q", [1, 2, 3])
    refresh = planner.bind_scoped_prices(masks, lengths, "b", packed=packed)
    first = refresh()
    assert first.readonly and first.tolist() == [7., -1., 19.]
    storage = first.obj
    first.release()
    masks[:] = bytes([0, 1, 1])
    lengths[2] = 4
    second = refresh()
    assert second.obj is storage and second.tolist() == [-1., 13., 25.]
    masks[2] = 2
    with pytest.raises(kernel.PlanningError):
        refresh()
    masks[2] = 1
    lengths[2] = -1
    with pytest.raises(kernel.PlanningError):
        refresh()
    lengths.pop()
    masks.pop()
    with pytest.raises(kernel.PlanningError):
        refresh()
    lengths.append(0)
    masks.append(1)
    assert refresh().tolist() == [-1., 13., 1.]
    assert not planner.bind_scoped_prices(b"", [], "b", packed=packed)()
    with pytest.raises(ValueError, match="fuel"):
        planner.bind_scoped_prices(masks, lengths, "b", fuel=-1, packed=packed)


@pytest.mark.parametrize("width", [1, 7, 8, 9, 16, 17, 65])
def test_packed_scope_boundaries(width: int) -> None:
    available = tuple(f"v{i}" for i in range(width))
    goal = available[-1]
    planner = GroundPlanner([], available, goals=(goal,))
    stride = (width + 7) // 8
    high = (1 << (width - 1)).to_bytes(stride, "little")
    masks = bytes(stride) + high + bytes(stride)
    assert planner.scoped_prices(memoryview(masks), [0, 1, 2], goal, packed=True) == array("d", [-1., 0., -1.])
    assert planner.scoped_prices(b"", [], goal, packed=True) == array("d")
    refresh = planner.bind_scoped_prices(memoryview(masks), [0, 1, 2], goal, packed=True)
    assert refresh().tolist() == [-1., 0., -1.]
    kernel = native.load("planning")
    assert kernel is not None
    for invalid in (masks[:-1], masks + b"\0"):
        with pytest.raises(kernel.PlanningError) as failure:
            planner.scoped_prices(invalid, [0, 1, 2], goal, packed=True)
        assert failure.value.code == 2
    if width % 8:
        with pytest.raises(kernel.PlanningError) as failure:
            planner.scoped_prices((1 << width).to_bytes(stride, "little"), [1], goal, packed=True)
        assert failure.value.code == 1


@pytest.mark.parametrize("required", [frozenset(), frozenset({1, 2})])
def test_joined_graph_decodes_only_inspected_bindings(
        monkeypatch: pytest.MonkeyPatch, required: frozenset[int]) -> None:
    from nca.planner import specialize

    modules = [
        Declaration(Manifest("missing", "1", Contract(("absent",), "dead"))),
        Declaration(Manifest("pair", "1", Contract(("x[?b]", "y[?a,?b]"), "goal"))),
    ]
    available = ("x[pair[p,q]]", "x[pair[p,q]]", "y[t,pair[p,q]]")
    with monkeypatch.context() as patch:
        def fail(*args: object) -> str:
            raise AssertionError("price and frontier setup must not unpack bindings")

        patch.setattr(specialize, "_decode", fail)
        planner = GroundPlanner(modules, available, goals=("goal", "unknown"), required=required,
                                specialization_fuel=3)
        batch = planner.solve([1], fuel=3)
        assert batch.cost(0, "unknown") is None
        assert batch.cost(0, "goal") == 1.
        front = planner.frontiers([1], "goal", {}, fuel=3)
        assert front.prices()[0] == 1.
    assert batch.result(0, "goal") == _reference_min(
        modules, available, "goal", 1, 3, required=required)
    assert front.result(0) == _reference_pareto(
        modules, available, "goal", 1, {}, 3, required=required)


def test_native_graph_rejects_short_columns_and_invalid_charges() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for short in range(5):
        columns = [array(kind, [0]) * int(i != short) for i, kind in enumerate("qqqqd")]
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.install([0], [0, -1], [2], [0], [1.], array("q", [0]) * 4,
                           array("q", [0]) * 5, *columns)
        assert failure.value.code == 4
    for charges, code in [([], 1), ([-1.], 3), ([float("nan")], 3), ([float("inf")], 3)]:
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.install([0], [0, -1], [2], [0], charges, array("q", [0]) * 4,
                           array("q", [0]) * 5, *(array(kind, [0]) for kind in "qqqqd"))
        assert failure.value.code == code


def test_native_join_retry_preserves_columns_at_workspace_limit() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    arities = [0] * 8 + [1, 1, 0]
    program = [10, 8, -1, 9, -2]
    available = [word for head in (8, 9) for leaf in range(8) for word in (head, leaf)]
    # 64 bindings use eight record words each and exceed the initial estimate.
    capacity = 512
    kinds = "qqqqqqd"
    buffers = [array(kind, [0]) * count for kind, count in zip(
        kinds, [capacity, capacity, capacity // 2, capacity // 2, capacity // 2,
                capacity, capacity // 2], strict=True)]
    layout = kernel.install(arities, program, [5], available, [1.], *buffers)
    packed = kernel.install_joined(arities, program, [5], available, [1.], 16 * capacity)
    counts = [layout["terms"], layout["records"], layout["rules"], layout["rules"],
              layout["rules"], layout["ports"], layout["rules"]]
    assert packed["layout"] == layout
    assert packed["columns"] == b"".join(column[:count].tobytes()
                                        for column, count in zip(buffers, counts, strict=True))
    with pytest.raises(kernel.PlanningError) as failure:
        kernel.install_joined(arities, program, [5], available, [1.], 16 * capacity - 1)
    assert failure.value.code == 4
    with pytest.raises(kernel.PlanningError) as failure:
        kernel.install_joined(arities, program, [5], available, [float("nan")], 16 * capacity)
    assert failure.value.code == 3


def test_early_input_tests_preserve_binding_order_and_original_ports() -> None:
    from nca.planner.specialize import JoinedGraph, specialize

    kernel = native.load("planning")
    assert kernel is not None
    available = ("x[c]", "x[b]", "x[a]", "y[f]", "y[e]", "test[a]", "test[b]", "fixed")
    inputs = ("x[?u]", "y[?v]", "test[?u]", "fixed", "y[?v]")
    module = Declaration(Manifest("join", "1", Contract(inputs, "goal")))
    graph = specialize(kernel, [module], available, ("goal",), 2, 4096)
    assert isinstance(graph, JoinedGraph)
    assert list(graph.limits) == [5, 10, 15, 20]
    assert [graph.binding(i) for i in range(4)] == [
        (("u", u), ("v", v)) for u in ("b", "a") for v in ("f", "e")]
    assert list(graph.inputs) == [
        1, 3, 6, 7, 3, 1, 4, 6, 7, 4, 2, 3, 5, 7, 3, 2, 4, 5, 7, 4]
    assert plan_min([module], available, "goal", 1, 2) == _reference_min(
        [module], available, "goal", 1, 2)


def test_competing_producers_keep_binding_order_before_pricing() -> None:
    rng = Random(3817)
    available = ("seed", "seed", "other")
    for trial in range(24):
        rules = [
            (("x[?u]", "y[?v]", "z[?u]"), "goal"),
            (("x[?u]",), "middle"),
            (("seed",), "helper"), (("other",), "extra"),
        ]
        for name in ("x[a]", "x[b]", "y[a]", "y[b]", "z[a]", "z[b]"):
            rules.extend([(rng.choice([("helper",), ("middle",), ("extra",)]), name),
                          (rng.choice([("seed",), ("other",), ()]), name)])
        rng.shuffle(rules)
        modules: list[Module] = [
            Declaration(Manifest(str(i), "1", Contract(args, out), rng.choice((0., 0., 1.))))
            for i, (args, out) in enumerate(rules)]
        rates = {m.manifest.ref: rng.choice((None, 0., 0., .25)) for m in modules}

        def error(module: Module) -> float | None:
            return rates[module.manifest.ref]

        required = (frozenset[int](), frozenset({1}), frozenset({0, 2}))[trial % 3]
        planner = GroundPlanner(modules, available, goals=("goal",), specialization_fuel=5,
                                required=required)
        index = ProducerIndex(modules)
        batch = WitnessBatch([planner, GroundPlanner([], ("given",)), planner])
        queries = batch.pack([(0, "goal", 2, False), (1, "given", 2, True), (2, "goal", 2, True)])
        for fuel in (2, 3, 4, 5):
            batch.refresh(queries, fuel=fuel)
            shallow = _shallow(index, index.size, available, "goal", fuel, required)
            assert planner.shallow("goal", fuel=fuel) == shallow
            result = batch.result(0)
            assert (None if result is None else result[2]) == shallow
            assert result is None or result[0] is None
            assert batch.result(1) == (0, 1, Given("given"))
            expected = next(((k, d, route) for k in range(index.size + 1)
                             for d in range(1, fuel + 1)
                             if (route := _plan(index, k, available, "goal", d,
                                                required=required)) is not None), None)
            assert planner.stable("goal", fuel=fuel) == expected
            assert batch.result(2) == expected
            assert planner.solve([1], fuel=fuel).result(0, "goal") == _reference_min(
                modules, available, "goal", 1, fuel, required=required)
            assert planner.frontiers([1], "goal", error, fuel=fuel).result(0) == _reference_pareto(
                modules, available, "goal", 1, error, fuel, required=required)


def test_late_helper_changes_binding_only_outside_the_earliest_prefix() -> None:
    rules = [(("x[?u]", "gate"), "goal"), (("helper",), "x[a]"), ((), "x[b]"),
             ((), "x[a]"), (("seed",), "gate"), ((), "seed"), ((), "helper")]
    modules: list[Module] = [Declaration(Manifest(str(i), "1", Contract(args, out)))
                             for i, (args, out) in enumerate(rules)]
    planner = GroundPlanner(modules, (), goals=("goal",), specialization_fuel=4)
    gate = Apply(modules[4], (Apply(modules[5], ()),))
    first = Apply(modules[0], (Apply(modules[2], ()), gate), binding=(("u", "b"),))
    later = Apply(modules[1], (Apply(modules[6], ()),))
    assert planner.stable("goal", fuel=4) == (6, 3, first)
    assert planner.shallow("goal", fuel=4) == Apply(
        modules[0], (later, gate), binding=(("u", "a"),))


def test_ordered_witness_rejects_invalid_origins_and_limits() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for origins, generations, capacity, code in [
        ([-1], [1], 1, 1), ([1], [1], 1, 1), ([0], [2], 1, 1),
        ([], [2], 1, 1), ([0], [1], 0, 4), ([], [1], -1, 2),
    ]:
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.ordered_witness([0], [0], [0], [], [1], origins, generations,
                                   [0], [0], [0], [], 0, 1, 1, capacity, True, array("q", [0]))
        assert failure.value.code == code


def test_precedence_rejects_invalid_tables_and_oversized_schedules() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for table in ([0], [-1, 1], [1, 2], [0, 1, 1, 1]):
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.ordered_solve(table, [0], [0, 0], [0, 0], [0, 0], [], [1., 2.],
                                 [], [], [1], 2, True, array("d", [0.]), array("q"))
        assert failure.value.code == (2 if len(table) == 1 else 1)
    for offsets, variants in [([0, 2], []), ([1, 0], []), ([0, 1], [1, 0]), ([0, 1], [2])]:
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.precedence([0], [0, 0], [0, 0], [], offsets, [0, 1], variants,
                              array("q", [0]) * (2 + len(variants)))
        assert failure.value.code == 1
    modules = [Declaration(Manifest(str(i), "1", Contract(args, output))) for i, (args, output)
               in enumerate([(("x[?a]",), "goal"), (("b",), "x[a]"), ((), "x[b]"),
                             ((), "x[a]"), ((), "b")])]
    with pytest.raises(MemoryError, match="binding order"):
        GroundPlanner(modules, ("c",), goals=("goal",), specialization_fuel=10,
                      required=frozenset({0}), max_specialization_bytes=400)


def test_witness_shares_children_across_ports_and_frontier_roots() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    graph = ([1, 0], [1], [2], [0, 0])
    assert kernel.extract(*graph, [-1, -1, -1, 0], [], [], [], 0, 3, 1) == [
        -1, 0, 0, 2, 0, 0, 3, -1, 1]
    assert kernel.extract(*graph, [-1, 0, 0], [0, 0, 2], [0] * 4, [-1, -1, 1], -1, 2, 1) == [
        -1, 0, 0, 2, 0, 0, 2, -1, 1, 0, 2, 0, 0, 1, -1, 2]


def test_witness_traversal_is_iterative() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    depth = 4096
    records = kernel.extract([1], [0], [1], [0], [-1] + [0] * depth,
                             [], [], [], 0, depth, 0)
    assert records == [-1, 0] + [v for i in range(depth) for v in (0, 1, i)] + [depth, -1, depth]


def test_witness_rejects_corrupt_reachable_decisions() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    graph = ([1, 0], [1], [1], [0])
    for rules, starts, children, links, floor, root in [
        ([-1, -1, -1, 0], [], [], [], 2, 3),  # crosses the query boundary
        ([-1, -1], [], [], [], 0, 1),  # missing producer
        ([-1, 0], [0, 0], [1], [-1, -1], -1, 1),  # self edge
        ([-1, 0], [0, 1], [0], [-1, -1], -1, 1),  # missing port
        ([-1, 0], [0, 0], [0], [-1, 1], -1, 1),  # root cycle
        ([-1, 0], [0, 0], [0], [-1, 2], -1, 1),  # invalid next root
    ]:
        with pytest.raises(kernel.PlanningError):
            kernel.extract(*graph, rules, starts, children, links, floor, root, 1)


def test_scope_templates_relocate_only_ordinary_arguments() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    # A slot in the second scope and an ordinary input in the caller.
    # Only the root has the sequence source, which introduces one map.
    origins = array("q", [9, 9, 9])
    outputs = array("q", [1, 9, 9])
    splits = array("q", [1, 9, 9])
    ends = array("q", [2, 9, 9])
    inputs = array("q", [4, 0, 9, 9, 9, 9])
    prices = array("d", [3., 9., 9.])
    fixed = array("d", [2., 0., 9., 9., 9., 9.])
    rates = array("d", [.5, 0., 9., 9., 9., 9.])
    assert kernel.populate(3, 1, [2, 0, 1], [0], [1, 1], origins, outputs, splits, ends,
                           inputs, prices, fixed, rates) == 3
    assert list(origins) == [0, -1, 0]
    assert list(outputs) == [1, 2, 4]
    assert list(splits) == [1, 3, 5]
    assert list(ends) == [2, 4, 6]
    assert list(inputs) == [4, 0, 3, 2, 4, 3]
    assert list(prices) == [3., 0., 3.]
    assert list(fixed) == [2., 0., 0., 0., 2., 0.]
    assert list(rates) == [.5, 0., 1., 0., .5, 0.]


def test_scope_validation_precedes_mutation() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for types, sequences, sources, limits, argument, code in [
        (2, [0, 1], [], [0, 0], 0, 1),
        (2, [0, 1, 2], [], [0, 0], 0, 1),
        (2, [0, 1, -1], [0], [1, 1], 0, 1),
        (2, [0, 1, -2], [], [0, 0], 0, 1),
        (2, [0, 1, 0], [1], [1, 1], 0, 1),
        (2, [0, 1, 0], [0], [1, 0], 0, 1),
        (2, [0, 1, 0], [0], [1, 1], 0, 2),
        (2, [], [], [0, 0], 2, 1),
        (2**62, [], [], [0, 0], 0, 4),
    ]:
        columns: list[array[int] | array[float]] = [
            array("q", values) for values in ([7, 7], [1, 7], [0, 7], [1, 7], [argument, 7])
        ]
        columns.extend(array("d", [0., 7.]) for _ in range(3))
        before = [list(column) for column in columns]
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.populate(types, 1, sequences, sources, limits, *columns)
        assert failure.value.code == code
        assert [list(column) for column in columns] == before


def test_changing_rates_match_independent_frontiers() -> None:
    from nca.abi import Slot
    from nca.optimize import cheapest_within

    slots: tuple[Slot, ...] = ((("a",), "b"),)
    modules = [
        Declaration(Manifest("first", "1", Contract(("a",), "b"), 1.)),
        Declaration(Manifest("other", "1", Contract(("a",), "b"), 3.)),
        Declaration(Manifest("combine", "1", Contract(("b", "b"), "c", slots), 2.,
                             (Calls(.5, .25),))),
    ]
    lengths = [0, 1, 2, 3] * 4
    for available, goal, required in [
        (("a", "a"), "c", frozenset({0, 1})),
        (("seq[a]",), "seq[b]", frozenset({0})),
    ]:
        planner = GroundPlanner(modules, available, goals=(goal,), required=required)
        rng = Random(247)
        rates = array("d")
        expected = []
        for length in lengths:
            row = {m.manifest.ref: rng.choice([None, 0., .125, .5]) for m in modules}
            for module in planner.risk_modules:
                bound = row[module.manifest.ref]
                rates.append(-1. if bound is None else bound)
            options = _reference_pareto(modules, available, goal, length,
                                        lambda m: row[m.manifest.ref], 4, False, required)
            option = cheapest_within(options, .375)
            expected.append(-1. if option is None else option.cost)
        batch = planner.risk_prices(lengths, goal, rates, fuel=4, max_error=.375)
        assert batch.prices().readonly and list(batch.prices()) == expected
        batch.refresh(lengths, [-1.] * len(rates))
        assert list(batch.prices()) == [-1.] * len(lengths)
        batch.refresh(lengths, rates)
        assert list(batch.prices()) == expected


def test_risk_columns_follow_active_modules_and_preserve_unknowns() -> None:
    absent = Declaration(Manifest("absent", "1", Contract(("missing[?a]",), "goal")))
    finish = Declaration(Manifest("finish", "1", Contract(("x[?a]",), "goal"), 1.))
    producer = Declaration(Manifest("source", "1", Contract((), "x[b]"), 2.))
    alternate = Declaration(Manifest("alternate", "1", Contract((), "goal"), 4.))
    planner = GroundPlanner([absent, finish, finish, producer, alternate], (), goals=("goal",),
                            specialization_fuel=3)
    assert planner.risk_modules == (finish, producer, alternate)
    seen: list[Module] = []

    def rate(module: Module) -> float | None:
        seen.append(module)
        return None if module is producer else 0.

    assert list(planner.frontiers([1], "goal", rate, fuel=3).prices()) == [4.]
    assert seen == [finish, producer, alternate]
    rows = [{"alternate@1": 0., "source@1": 0., "finish@1": 0.},
            {"source@1": -1., "finish@1": 0., "alternate@1": 0.},
            {"finish@1": -1., "source@1": 0., "alternate@1": -1.}]
    packed = planner.pack_risk_rates(rows)
    assert packed.tolist() == [0., 0., 0., 0., -1., 0., -1., 0., -1.]
    batch = planner.risk_prices([1, 1, 1], "goal", packed, fuel=3)
    assert list(batch.prices()) == [3., 4., -1.]


def test_mapped_risk_reads_changes_and_keeps_conversion_inputs_alive() -> None:
    module = Declaration(Manifest("item", "2", Contract((), "goal")))
    planner = GroundPlanner([module], ())
    assert not GroundPlanner([], ("a",)).pack_risk_rates([{}])
    assert not planner.pack_risk_rates([])
    with pytest.raises(KeyError, match="item@2"):
        planner.pack_risk_rates([{"item@1": 1.}])

    class MutableBound(int):
        def __float__(self) -> float:
            rows.clear()
            first.clear()
            assert planner.pack_risk_rates([{"item@2": .5}]).tolist() == [.5]
            return .25

    first: dict[str, float] = {"item@2": MutableBound(0)}
    last = {"item@2": .75}
    rows = [first, last]
    packed = planner.pack_risk_rates(rows)
    assert not rows and not first
    assert packed.tolist() == [.25, .75]
    last["item@2"] = 0.
    assert planner.pack_risk_rates([last]).tolist() == [0.]
    assert packed.tolist() == [.25, .75]

    class FailedBound(int):
        def __float__(self) -> float:
            raise ArithmeticError("no measurement")

    with pytest.raises(ArithmeticError, match="no measurement"):
        planner.pack_risk_rates([last, {"item@2": FailedBound()}])


def test_risk_workspace_is_reused_and_invalid_rows_invalidate_results() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    planner = GroundPlanner([Declaration(Manifest("one", "1", Contract((), "goal")))], ())
    lengths = [1] * 64
    with pytest.raises(MemoryError):
        planner.risk_prices(lengths, "goal", [0.] * 64, fuel=1, max_workspace_bytes=55)
    batch = planner.risk_prices(lengths, "goal", [0.] * 64, fuel=1, max_workspace_bytes=56)
    for bad in [[0.] * 63, [0.] * 65, *([0.] * 63 + [v] for v in (-2., float("inf"), float("nan")))]:
        with pytest.raises(kernel.PlanningError):
            batch.refresh(lengths, bad)
        with pytest.raises(RuntimeError, match="invalid frontier"):
            batch.prices()
        batch.refresh(lengths, [0.] * 64)
        assert list(batch.prices()) == [1.] * 64
    assert not planner.risk_prices([], "goal", [], fuel=1).prices()
    assert list(GroundPlanner([], ("a",)).risk_prices([1, 2], "a", []).prices()) == [0., 0.]
    with pytest.raises(kernel.PlanningError):
        planner.risk_prices([], "goal", [0.])


def test_invalid_native_rate_tables_are_rejected() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for ids, origins, records, variants in [
        ([1], [0], [], []), ([0], [1], [], []), ([0], [-1], [0], []),
        ([0], [0], [1], []), ([0], [0], [], [1]),
    ]:
        with pytest.raises(kernel.PlanningError):
            kernel.risk_columns(ids, origins, records, variants,
                                array("q", [0]) * (len(origins) + len(variants)))
    for column, value in [(-2, 0.), (1, 0.), (0, -2.), (0, float("nan"))]:
        buffer = array("d", [7., 8.])
        with pytest.raises(kernel.PlanningError):
            kernel.risk_project([-1, column], [value], buffer)
        assert list(buffer) == [7., 8.]


def test_shallow_reconsiders_earlier_producers_with_spare_depth() -> None:
    from nca.planner import plan

    modules: list[Module] = [
        Declaration(Manifest(str(i), "1", Contract(inputs, goal), cost))
        for i, (inputs, goal, cost) in enumerate([
            (("middle",), "left", 9.), ((), "left", 0.), ((), "middle", 1.),
            (("middle",), "right", 1.), (("left", "right"), "answer", 1.)])]
    planner = GroundPlanner(modules, ())
    middle = Apply(modules[2], ())
    answer = Apply(modules[4], (Apply(modules[0], (middle,)), Apply(modules[3], (middle,))))
    assert planner.shallow("answer", fuel=2) is None
    assert planner.shallow("left") == Apply(modules[1], ())
    assert planner.shallow("answer", fuel=10**9) == answer
    assert plan(modules, (), "answer") == answer
    with pytest.raises(MemoryError):
        planner.shallow("answer", max_workspace_bytes=1)


def test_shallow_matches_independent_search() -> None:
    rng = Random(2026)
    kinds = ("a", "b", "c", "d", "seq[a]", "seq[b]")
    for _ in range(100):
        modules: list[Module] = []
        for i in range(10):
            args = tuple(rng.sample(kinds, rng.randrange(3)))
            slots = ((("a",), "b"),) if rng.randrange(4) == 0 else ()
            contract = Contract(args, rng.choice(kinds), slots)
            modules.append(Declaration(Manifest(str(i), "1", contract,
                                                calls=(Calls(1., 0.),) if slots else ())))
        available = ("a", "seq[a]")
        required = frozenset(i for i in range(2) if rng.randrange(2))
        planner = GroundPlanner(modules, available, goals=kinds, required=required)
        index = ProducerIndex(modules)
        for goal in kinds:
            fuel = rng.randrange(6)
            assert planner.shallow(goal, fuel=fuel) == _shallow(
                index, index.size, available, goal, fuel, required)
            expected = next(((k, d, route) for k in range(index.size + 1)
                             for d in range(1, fuel + 1)
                             if (route := _plan(index, k, available, goal, d,
                                                required=required)) is not None), None)
            assert planner.stable(goal, fuel=fuel) == expected


def test_shallow_depth_masks_and_invalid_graphs() -> None:
    modules: list[Module] = [Declaration(Manifest("rule", "1", Contract(("a",), "b")))]
    planner = GroundPlanner(modules, ("a", "b"))
    masks = bytes([0, 0, 1, 0, 0, 1, 1, 1])
    assert list(planner.scoped_depths(masks, "b")) == [0, 2, 1, 1]
    assert list(planner.scoped_depths(masks, "b", fuel=0)) == [0] * 4
    assert not planner.scoped_depths(b"", "b")
    with pytest.raises(ValueError):
        planner.scoped_depths(b"\x01", "b")
    kernel = native.load("planning")
    assert kernel is not None
    with pytest.raises(kernel.PlanningError):
        planner.scoped_depths(bytes([1, 2]), "b")
    with pytest.raises(kernel.PlanningError):
        kernel.shallow([], bytes([1]), [0], [1], [-1], 0, 2, 2)


def test_public_shallow_dispatch_with_repeated_arguments(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca import planner

    def unexpected(*args: object) -> None:
        raise AssertionError("unexpected reference search")

    monkeypatch.setattr(planner, "_shallow", unexpected)
    repeated = Declaration(Manifest("pair", "1", Contract(("a", "a"), "b")))
    expected = Apply(repeated, (Given("a"), Given("a", 1)))
    assert planner.plan([repeated], ("a", "a"), "b") == expected
    assert planner.plan_stable([repeated], ("a", "a"), "b") == expected
    generic = Declaration(Manifest("wrap", "1", Contract(("?x",), "box[?x]")))
    assert planner.plan([generic], ("a",), "box[a]") == Apply(
        generic, (Given("a"),), binding=(("x", "a"),))


def test_stable_earlier_prefix_wins_even_after_shortcut(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca import planner

    def unexpected(*args: object) -> None:
        raise AssertionError("unexpected reference prefix search")

    monkeypatch.setattr(planner, "_shallow", unexpected)
    rules = [Declaration(Manifest(str(i), "1", Contract(args, goal))) for i, (args, goal)
             in enumerate([(("x",), "goal"), (("a",), "x"), ((), "goal")])]
    index = ProducerIndex(rules[:2])
    route = Apply(rules[0], (Apply(rules[1], (Given("a"),)),))
    assert planner.plan_stable_indexed(index, ("a",), "goal") == route
    index.append(rules[2])
    assert planner.plan_stable_indexed(index, ("a",), "goal") == route
    assert planner.plan_stable(rules, ("a",), "goal") == route
    graph = GroundPlanner(rules, ("a",))
    assert graph.stable("goal", fuel=1) == (3, 1, Apply(rules[2], ()))
    assert graph.stable("goal", fuel=10**9) == (2, 3, route)
    assert graph.stable("goal", fuel=0) is None
    assert graph.stable("a") == (0, 1, Given("a"))
    assert list(graph.scoped_prefixes(bytes([0, 1]), "goal")) == [3, 2]
    with pytest.raises(MemoryError):
        graph.stable("goal", max_workspace_bytes=0)


def test_stable_prefix_keeps_registration_numbers_after_specialization() -> None:
    rules = [Declaration(Manifest(str(i), "1", Contract(args, goal))) for i, (args, goal)
             in enumerate([(("?a",), "unrelated[?a]"), (("?a",), "box[?a]")])]
    graph = GroundPlanner(rules, ("a",), goals=("box[a]",), specialization_fuel=3)
    assert graph.stable("box[a]", fuel=3) == (
        2, 2, Apply(rules[1], (Given("a"),), binding=(("a", "a"),)))
    assert list(graph.scoped_prefixes(bytes([0, 1]), "box[a]", fuel=2)) == [-1, 2]


def test_map_generation_uses_source_availability_and_rejects_corrupt_ports() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    # Both structural rules see the same declared provider in this
    # scope, but the second source is already supplied by the caller.
    outputs = [1, 2, 2, 3]
    ends = [0, 2, 4, 6]
    inputs = [0, 1, 1, 0, 0, 1]
    result = array("q", [0]) * 4
    kernel.generations(bytes([1, 0, 0, 0]), outputs, ends, inputs, [5],
                       [0, -1, -1], [], [1], result)
    assert list(result) == [5, 5, 0, 5]
    with pytest.raises(kernel.PlanningError):
        kernel.generations(bytes(4), outputs, ends, inputs, [5], [0, -1, -1], [], [1], result)
    with pytest.raises(kernel.PlanningError):
        kernel.generations(bytes(4), outputs, ends, inputs, [5], [-1, -1, -1], [], [1], result)
    with pytest.raises(kernel.PlanningError):
        kernel.stable([1, -1, 0, 1], bytes(4), outputs, ends, inputs, 2, 3, 12, array("q", [0]))


def test_ground_registration_packs_ordered_scope_members() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    members = array("q", [1, 1, 0, 1, 0])
    given = bytearray([9] * 6)
    columns = [array("q") for _ in range(5)]
    charges = [array("d") for _ in range(3)]
    assert kernel.register_ground([3, 3, 5], members, given, 2, 0, [], [], [0, 0, 0],
                                  *columns, *charges) == 0
    assert list(members) == [1, 1, 0, 5, 4]
    assert list(given) == [1, 1, 0, 0, 1, 1]


def test_ground_registration_rejects_invalid_scope_members() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for width, limits, member, size in [
        (2, [0], 0, 4), (2, [1, 0], 0, 4), (2, [0, 2], 0, 4), (2, [0, 0], 0, 4),
        (2, [1, 1], -1, 4), (2, [1, 1], 2, 4), (2, [1, 1], 0, 3), (2**62, [1, 1], 0, 4),
    ]:
        with pytest.raises(kernel.PlanningError):
            kernel.register_ground(limits, array("q", [member]), bytearray(size), width, 0,
                                   [], [], [0, 0], *(array("q") for _ in range(5)),
                                   *(array("d") for _ in range(3)))


def test_sequence_sources_keep_the_first_occurrence_in_each_scope() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    limits = array("q", [-1, -1, -1])
    sources = kernel.map_sources([3, 0, 3, 1, 2], [4, 4, 5], [-1, 0, 1, 2], [2, 1, 2, 0], limits)
    assert sources == [2, 0, 1, 1, 0, 1, 0]
    assert list(limits) == [3, 5, 7]
    for capacity in (0, 1, 6, 7, 9):
        limits = array("q", [-1, -1, -1])
        rows = array("q", [-1]) * capacity
        count = kernel.map_sources_into([3, 0, 3, 1, 2], [4, 4, 5], [-1, 0, 1, 2],
                                        [2, 1, 2, 0], limits, rows)
        assert count == len(sources)
        assert list(rows) == sources[:capacity] + [-1] * max(0, capacity - count)
        assert list(limits) == [3, 5, 7]


def test_sequence_sources_validate_indices_before_writing_limits() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for members, ends, rows, outputs in [
        ([0], [2, 1], [0], []), ([0], [-1, 1], [0], []), ([0], [0, 0], [0], []),
        ([-1], [0, 1], [0], []), ([1], [0, 1], [0], []), ([], [0, 0], [0], [-1]),
        ([], [0, 0], [0], [1]), ([], [0, 0], [0, 0], []), ([], [0, 0], [-2], []),
        ([], [0], [], []),
    ]:
        limits = array("q", [9, 9])
        with pytest.raises(kernel.PlanningError):
            kernel.map_sources(members, ends, rows, outputs, limits)
        buffer = array("q", [7, 7])
        with pytest.raises(kernel.PlanningError):
            kernel.map_sources_into(members, ends, rows, outputs, limits, buffer)
        assert list(buffer) == [7, 7]
        assert list(limits) == [9, 9]


def test_layered_witness_shares_terms_without_discounting_uses() -> None:
    source = Declaration(Manifest("source", "1", Contract(("a",), "b")))
    via = Declaration(Manifest("via", "1", Contract(("b",), "c")))
    join = Declaration(Manifest("join", "1", Contract(("b", "c"), "d")))
    graph = GroundPlanner([source, via, join], ("a",))
    result = graph.minimum("d", 1, fuel=4)
    assert result is not None
    tree, cost = result
    assert cost == 4.
    assert isinstance(tree, Apply) and isinstance(tree.args[1], Apply)
    assert tree.args[0] is tree.args[1].args[0]


def test_layered_witness_distinguishes_same_rule_with_different_children() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    # Two producers of vertex 1. Rule 2 consumes different producers at
    # different depths, so its two records must remain distinct.
    rules = [-1] * 25
    rules[6], rules[11] = 0, 1
    rules[12], rules[17], rules[18], rules[24] = 2, 2, 3, 4
    records = kernel.extract([1, 0, 0, 0, 0], [1, 1, 2, 3, 4], [1, 1, 2, 3, 5],
                             [0, 1, 2, 2, 3], rules, [], [], [], 0, 24, 4)
    assert records == [-1, 0, 0, 1, 0, 2, 1, 1, 3, 1, 2, 1, 0, 2, 1, 4, 4, 2, 5, 3, 24, -1, 6]
