"""Input-determined generic producers in the native planner."""

from array import array
from dataclasses import dataclass
from random import Random
from warnings import catch_warnings, simplefilter

import pytest

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.index import ProducerIndex
from nca.optimize import _reference_min, _reference_pareto
from nca.planner import Apply, CoverageBatch, Given, Map, MapBatch, MapPlanner, _plan, _shallow, plan
from nca.planner.ground import GroundPlanner, UnsupportedContract
from nca.planner.witnesses import WitnessBatch

pytestmark = pytest.mark.skipif(native.load("planning") is None, reason="native planner disabled")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot execute an expert")


def test_forward_instances_match_search_and_pricing() -> None:
    rng = Random(7319)
    available = ("a", "b")
    for trial in range(40):
        rules = [(("?t",), "wrap[?t]"), (("wrap[?u]",), "?u"),
                 (("wrap[?x]", "tag[?x]"), "goal"), ((), "tag[a]"),
                 (("b",), "tag[b]"), (("tag[?x]",), "wrap[?x]"),
                 (("wrap[?t]", "tag[?u]"), "pair[?u,?t]"),
                 (("pair[?x,?y]",), "goal"), (("a",), "wrap[b]")]
        rng.shuffle(rules)
        modules: list[Module] = [Declaration(Manifest(str(i), "1", Contract(args, output),
                                                     rng.choice((0., 1., 2.))))
                                 for i, (args, output) in enumerate(rules)]
        errors = {m.manifest.ref: rng.choice((0., .125, .25)) for m in modules}
        required = (frozenset[int](), frozenset({0}), frozenset({0, 1}))[trial % 3]
        planner = GroundPlanner(modules, available, goals=("goal",), specialization_fuel=4,
                                required=required)
        batch = WitnessBatch([planner])
        queries = batch.pack([(0, "goal", 4, False), (0, "goal", 4, True)])
        index = ProducerIndex(modules)
        for fuel in range(1, 5):
            batch.refresh(queries, fuel=fuel)
            answer = _shallow(index, index.size, available, "goal", fuel, required)
            assert planner.shallow("goal", fuel=fuel) == answer
            shallow = batch.result(0)
            assert (None if shallow is None else shallow[2]) == answer
            expected = next(((k, d, route) for k in range(index.size + 1)
                             for d in range(1, fuel + 1)
                             if (route := _plan(index, k, available, "goal", d,
                                                required=required)) is not None), None)
            assert batch.result(1) == planner.stable("goal", fuel=fuel) == expected
            assert planner.solve([1], fuel=fuel).result(0, "goal") == _reference_min(
                modules, available, "goal", 1, fuel, required=required)
            assert planner.frontiers([1], "goal", errors, fuel=fuel).result(0) == _reference_pareto(
                modules, available, "goal", 1, errors, fuel, required=required)


def test_rank_can_alternate_after_the_type_set_stops_growing() -> None:
    rules = [(("p[?a,?b]",), "goal"), (("p[?a,?b]",), "p[?b,?a]"),
             ((), "p[x,y]"), ((), "p[y,x]")]
    modules: list[Module] = [Declaration(Manifest(str(i), "1", Contract(args, output), 0.))
                             for i, (args, output) in enumerate(rules)]
    planner = GroundPlanner(modules, (), goals=("goal",), specialization_fuel=11)
    for fuel in range(2, 12):
        result = planner.solve([1], fuel=fuel).result(0, "goal")
        assert result == _reference_min(modules, (), "goal", 1, fuel)
        assert result is not None and isinstance(result[0], Apply)
        assert result[0].binding[0][1] == ("x" if fuel % 2 == 0 else "y")


def test_forward_goals_do_not_seed_expansion_or_require_decoding(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.planner import specialize

    wrap = Declaration(Manifest("wrap", "1", Contract(("?x",), "box[?x]")))
    drop = Declaration(Manifest("drop", "1", Contract(("box[?x]",), "goal")))
    modules = [drop, wrap]
    goals = ("goal", "missing", "goal", "a", "box[missing]")
    with monkeypatch.context() as context:
        def reject(*args: object) -> str:
            raise AssertionError("installation decoded an intermediate type")

        context.setattr(specialize, "_decode", reject)
        planner = GroundPlanner(modules, ("a",), goals=goals, specialization_fuel=3)
        assert planner.shallow("goal", fuel=2) is None
        assert planner.shallow("box[missing]", fuel=3) is None
        assert planner.shallow("a", fuel=1) == Given("a")
    wrapped = Apply(wrap, (Given("a"),), binding=(("x", "a"),))
    assert planner.stable("goal", fuel=3) == (2, 3, Apply(drop, (wrapped,), binding=(("x", "a"),)))
    with pytest.raises(MemoryError):
        GroundPlanner(modules, ("a",), goals=goals, specialization_fuel=3,
                      max_specialization_bytes=80)
    ambiguous = Declaration(Manifest("open", "1", Contract((), "box[?x]")))
    with pytest.raises(UnsupportedContract):
        GroundPlanner([drop, ambiguous], (), goals=goals, specialization_fuel=3)


def test_forward_rejects_unbound_variables_and_incomplete_query_buffers() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for fuel, program, queries, count in [
        (-1, [0], [], 0), (2, [-1], [], 0), (2, [-2, -1], [], 0),
        (2, [-1, -2], [], 0), (2, [0], [-1], 1), (2, [0], [0], 0),
        (2, [0], [0, 0], 1), (2, [0], [], 1), (2, [0], [1], 1),
    ]:
        with pytest.raises(kernel.PlanningError):
            kernel.forward(fuel, queries, array("q", [0]) * count, [0], program,
                           [len(program)], [], [1.], *(array("q", [0]) * 16 for _ in range(6)),
                           array("d", [0.]) * 16)


def test_output_determined_positions_survive_pattern_closure() -> None:
    pair = Declaration(Manifest("pair", "1", Contract(("?x", "?x"), "wrap[?x]")))
    drop = Declaration(Manifest("drop", "1", Contract(("wrap[?x]",), "goal")))
    modules = [drop, pair]
    available = ("a", "a")
    graph = GroundPlanner(modules, available, goals=("wrap[a]", "goal"), specialization_fuel=3)
    wrapped = Apply(pair, (Given("a"), Given("a", 1)), binding=(("x", "a"),))
    expected = Apply(drop, (wrapped,), binding=(("x", "a"),))
    assert _shallow(ProducerIndex(modules), 2, available, "goal", 3) == expected
    assert graph.shallow("wrap[a]", fuel=3) == wrapped
    assert graph.stable("goal", fuel=3) == (2, 3, expected)


@pytest.mark.parametrize("layers", [1, 2, 4])
def test_source_only_needs_map_scope_below_requested_depth(layers: int) -> None:
    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("convert", "1", Contract(("a",), "b"))),
    ]
    root = ("box[" * layers + "seq[a]" + "]" * layers,)
    depth = layers + 1
    goals = ("seq[a]", "seq[b]")
    index = ProducerIndex(modules)
    required = frozenset({0})
    planner = GroundPlanner(modules, root, goals=goals, specialization_fuel=depth, required=required)
    assert planner.shallow(goals[0], fuel=depth) is not None
    assert planner.shallow(goals[1], fuel=depth) is None
    for goal in goals:
        for fuel in range(1, depth + 1):
            route = _shallow(index, index.size, root, goal, fuel, required)
            assert planner.shallow(goal, fuel=fuel) == route
            assert planner.solve([3], fuel=fuel).result(0, goal) == _reference_min(
                modules, root, goal, 3, fuel, required=required)
            assert planner.frontiers([3], goal, {}, fuel=fuel).result(0) == _reference_pareto(
                modules, root, goal, 3, {}, fuel, required=required)
    first = GroundPlanner(modules, root, goals=goals, specialization_fuel=depth + 1,
                          required=required)
    assert first._scopes == (root, ("a",))
    batch = WitnessBatch([first])
    queries = batch.pack([(0, goals[1], depth + 1, True)])
    batch.refresh(queries, fuel=depth + 1)
    mapped = _shallow(index, index.size, root, goals[1], depth + 1, required)
    assert mapped is not None
    assert first.shallow(goals[1], fuel=depth) is None
    assert first.shallow(goals[1], fuel=depth + 1) == mapped
    assert batch.result(0) == first.stable(goals[1], fuel=depth + 1) == (2, depth + 1, mapped)
    assert first.solve([3], fuel=depth + 1).result(0, goals[1]) == _reference_min(
        modules, root, goals[1], 3, depth + 1, required=required)
    risks = {m.manifest.ref: .125 for m in modules}
    assert first.frontiers([3], goals[1], risks, fuel=depth + 1).result(0) == _reference_pareto(
        modules, root, goals[1], 3, risks, depth + 1, required=required)
    # Past the probe's depth, forward grounding supplies every map scope.
    deeper = GroundPlanner(modules, root, goals=goals, specialization_fuel=depth + 2)
    for goal in goals:
        assert deeper.shallow(goal, fuel=depth + 2) == _shallow(index, index.size, root, goal,
                                                                depth + 2, frozenset())
    assert plan(modules, root, goals[1], depth + 2, required) == mapped


def test_first_map_miss_preserves_the_requested_depth() -> None:
    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("convert", "1", Contract(("a",), "b"))),
        Declaration(Manifest("collect", "1", Contract(("seq[b]",), "target"))),
    ]
    root = ("box[seq[a]]",)
    index = ProducerIndex(modules)
    assert _shallow(index, 3, root, "target", 3) is None
    deeper = _shallow(index, 3, root, "target", 4)
    assert deeper is not None
    with catch_warnings():
        simplefilter("error", RuntimeWarning)
        assert plan(modules, root, "target", 4) == deeper
    for inputs in [("box[seq[a]]", "box[seq[b]]"), ("box[seq[seq[a]]]",)]:
        grounded = GroundPlanner(modules, inputs, goals=("target", inputs[0]), specialization_fuel=3)
        for goal in ("target", inputs[0]):
            assert grounded.shallow(goal, fuel=3) == _shallow(index, 3, inputs, goal, 3)
        missing = GroundPlanner(modules, inputs, goals=("unavailable",), specialization_fuel=5)
        assert missing.stable("unavailable", fuel=5) is None
        assert missing.solve([1], fuel=5).result(0, "unavailable") is None
        assert missing.frontiers([1], "unavailable", {}, fuel=5).result(0) == []


def test_query_and_unreachable_sequence_output_do_not_create_sources() -> None:
    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("missing", "1", Contract(("absent",), "seq[a]"))),
        Declaration(Manifest("consume", "1", Contract(("seq[?x]",), "goal"))),
    ]
    planner = GroundPlanner(modules, ("box[a]",), goals=("a", "seq[a]", "goal"), specialization_fuel=8)
    assert planner.stable("a", fuel=8) == (1, 2, Apply(modules[0], (Given("box[a]"),), binding=(("x", "a"),)))
    assert planner.shallow("seq[a]", fuel=8) is None
    assert planner.shallow("goal", fuel=8) is None
    absent = GroundPlanner(modules, ("absent",), goals=("goal",), specialization_fuel=8)
    assert absent.shallow("goal", fuel=8) == _shallow(ProducerIndex(modules), 3, ("absent",), "goal", 8)


def test_scoped_reach_handles_independent_bodies_and_stationary_layers() -> None:
    kernel = native.load("planning")
    assert kernel is not None

    def check(root: list[int], goals: list[int], fuel: int, words: int = 256) -> dict[str, int]:
        # Constructor 2 is unary. The first ordinary rule sends 0 to 1.
        # The second needs both 0 and 3, which distinct bodies cannot share.
        return kernel.coverage([0, 0, 1, 0, 0], [1, 0, 4, 0, 3], [2, 5], root, goals, fuel, 2,
                               *(array("q", [0]) * words for _ in range(3)))

    for levels in range(1, 5):
        prefix = [2] * levels
        for fuel in range(7):
            reached = check(prefix + [0], prefix + [1], fuel)
            assert reached["reached"] == (levels + 2 if fuel >= levels + 2 else 0)
    assert check([2, 0], [2, 1], 4) == {"reached": 3, "single_depth": 3}
    assert check([2, 0, 2, 3], [2, 1], 4) == {"reached": 3, "single_depth": 1}
    assert check([2, 0, 2, 3], [2, 4], 1_000_000)["reached"] == 0
    assert check([2, 0], [2, 4, 2, 1], 4)["reached"] == 3
    with pytest.raises(kernel.PlanningError) as exhausted:
        check([2, 0], [2, 1], 3, 5)
    assert exhausted.value.code == 4
    for invalid in [[-1], [5], [2], [2, 0, 2]]:
        with pytest.raises(kernel.PlanningError) as failure:
            check([2, 0], invalid, 3)
        assert failure.value.code == 1


def test_unique_source_remains_sufficient_until_another_can_map() -> None:
    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("convert", "1", Contract(("a",), "b"))),
    ]
    root = ("seq[a]",)
    goal = "seq[b]"
    planner = GroundPlanner(modules, root, goals=(goal,), specialization_fuel=3)
    answer = _shallow(ProducerIndex(modules), 2, root, goal, 3)
    assert answer is not None
    assert planner.shallow(goal, fuel=2) is None
    assert planner.shallow(goal, fuel=3) == answer
    assert planner.stable(goal, fuel=3) == (2, 3, answer)
    assert planner.solve([4], fuel=3).result(0, goal) == _reference_min(modules, root, goal, 4, 3)


def test_first_given_priority_certifies_hits_only() -> None:
    root = ("seq[a]",)
    goal = "seq[c]"
    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("first", "1", Contract(("a",), "b"))),
        Declaration(Manifest("second", "1", Contract(("b",), "c"))),
    ]
    expected = _shallow(ProducerIndex(modules), len(modules), root, goal, 4)
    assert expected is not None
    probe = GroundPlanner(modules, root, goals=(goal,), specialization_fuel=4, _probe=True)
    assert probe._priority_probe and probe.shallow(goal, fuel=4) == expected
    # Without the probe, forward grounding supplies the map scopes.
    grounded = GroundPlanner(modules, root, goals=(goal,), specialization_fuel=4)
    assert grounded.shallow(goal, fuel=4) == expected

    # Declared outputs follow givens. Keep registration order when
    # several of their bodies succeed at the same depth.
    modules[1] = Declaration(Manifest("other", "1", Contract(("seq[a]",), "seq[b]")))
    modules.extend([Declaration(Manifest("third", "1", Contract(("seq[a]",), "seq[d]"))),
                    Declaration(Manifest("fourth", "1", Contract(("d",), "c")))])
    for _ in range(2):
        later = _shallow(ProducerIndex(modules), len(modules), root, goal, 3)
        assert later is not None
        probe = GroundPlanner(modules, root, goals=(goal,), specialization_fuel=3, _probe=True)
        assert probe._priority_probe and probe.shallow(goal, fuel=3) == later
        modules[1], modules[3] = modules[3], modules[1]

    # Only one polymorphic source can reach the goal. It must be
    # seeded for backward expansion even though no output names it.
    modules = [modules[0], modules[2]]
    other_root = ("seq[a]", "box[seq[b]]")
    later = _shallow(ProducerIndex(modules), len(modules), other_root, goal, 3)
    assert later is not None
    probe = GroundPlanner(modules, other_root, goals=(goal,), specialization_fuel=3, _probe=True)
    assert probe._priority_probe and probe.shallow(goal, fuel=3) == later

    # Two viable polymorphic sources still need pattern search order.
    modules.append(Declaration(Manifest("also", "1", Contract(("d",), "c"))))
    for elements in [("b", "d"), ("d", "b")]:
        inputs = (*root, *(f"box[seq[{x}]]" for x in elements))
        winner = _shallow(ProducerIndex(modules), len(modules), inputs, goal, 3)
        assert winner is not None
        with pytest.warns(RuntimeWarning, match="Python search"):
            assert plan(modules, inputs, goal, 3) == winner


def test_sole_source_probe_does_not_drop_a_nested_body_on_miss() -> None:
    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("constant", "1", Contract((), "b"))),
    ]
    root = ("seq[seq[a]]",)
    goal = "seq[seq[b]]"
    winner = _shallow(ProducerIndex(modules), len(modules), root, goal, 3)
    assert winner is not None
    probe = GroundPlanner(modules, root, goals=(goal,), specialization_fuel=3, _probe=True)
    assert probe._priority_probe and probe.shallow(goal, fuel=3) is None
    with catch_warnings():
        simplefilter("error", RuntimeWarning)
        assert plan(modules, root, goal, 3) == winner


def test_map_search_decodes_only_the_winner(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.planner import specialize

    modules: list[Module] = [
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("convert", "1", Contract(("?x",), "pair[?x,?x]"))),
    ]
    root = ("seq[a]", "box[seq[b]]")
    goal = "seq[pair[b,b]]"
    expected = _shallow(ProducerIndex(modules), len(modules), root, goal, 3)
    assert expected is not None

    def reject(*args: object) -> None:
        pytest.fail("packed search must not unpack a catalog of instances")

    monkeypatch.setattr(specialize, "Instance", reject)
    assert plan(modules, root, goal, 3) == expected


def test_map_witness_validates_scopes_and_resource_bounds() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for source, goal, cells, error in [
        ([0], [2, 1], 128, 1), ([2], [2, 1], 128, 1),
        ([2, 0], [2, 1, 0], 128, 1), ([2, 0], [2, 1], 0, 4),
        ([2, 0], [2, 1], -1, 2),
    ]:
        with pytest.raises(kernel.PlanningError) as failure:
            kernel.map_witness([0, 0, 1], [1, 0, 2, -1, -1], [2, 5], [2, 0],
                               goal, source, 3, cells, *(array("q", [0]) * 64 for _ in range(2)))
        assert failure.value.code == error

    # A repeated supplied input requires the position-aware graph.
    with pytest.raises(kernel.PlanningError) as repeated:
        kernel.map_witness([0, 0, 1], [1, 0, 0, 2, -1, -1], [3, 6], [2, 0],
                           [2, 1], [2, 0], 3, 128, *(array("q", [0]) * 64 for _ in range(2)))
    assert repeated.value.code == 5


def test_coverage_batch_matches_independent_nested_searches() -> None:
    from nca.planner.specialize import CoverageBatch

    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("convert", "1", Contract(("a",), "b"))),
        Declaration(Manifest("pair", "1", Contract(("a", "c"), "d"))),
    ]
    index = ProducerIndex(modules)
    requests = [
        (root, (goal, "missing"), fuel)
        for root in [(), ("seq[a]", "seq[c]"), ("box[seq[a]]",), ("seq[seq[box[a]]]",)]
        for goal in ["seq[a]", "seq[b]", "seq[d]", "seq[seq[a]]", "seq[seq[b]]"]
        for fuel in range(6)
    ]
    expected = [next((d for d in range(1, fuel + 1)
                      if any(_plan(index, index.size, root, t, d) is not None for t in goals)), 0)
                for root, goals, fuel in requests]
    batch = CoverageBatch(modules, requests)
    for _ in range(2):
        results = batch.run()
        assert results.readonly and results[::2].tolist() == expected
    assert not CoverageBatch(modules, []).run()
    with pytest.raises(MemoryError, match="workspace_bytes"):
        CoverageBatch(modules, requests, workspace_bytes=24).run()
    with pytest.raises(ValueError, match="ground"):
        CoverageBatch(modules, [(("?x",), ("a",), 3)])
    with pytest.raises(UnsupportedContract):
        CoverageBatch([Declaration(Manifest("open", "1", Contract((), "?a")))], requests)


def test_coverage_batch_rejects_malformed_request_offsets() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for bounds in ([1, 1], [2, 1, 1], [1, 0, 1], [1, 1, -1], [2, 1, 1, 1, 1, 1]):
        with pytest.raises(kernel.PlanningError):
            kernel.coverage_batch([0, 1], [], [], [0], [0], bounds, 1,
                                  *(array("q", [0]) * 16 for _ in range(3)),
                                  array("q", [0]) * (2 * (len(bounds) // 3)))


def test_map_batch_preserves_variable_order_and_independent_scopes() -> None:
    modules: list[Module] = [
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("swap", "1", Contract(("pair[?x,?y]",), "out[?y,?x]"))),
        Declaration(Manifest("constant", "1", Contract((), "k"))),
    ]
    index = ProducerIndex(modules)
    requests = [
        (("seq[a]", "box[seq[pair[a,b]]]"), "seq[out[b,a]]", 3),
        (("pair[b,a]",), "out[a,b]", 2),
        (("seq[pair[b,a]]",), "seq[out[b,a]]", 3),
        ((), "k", 1),
        (("seq[k]",), "seq[k]", 1),
        (("box[seq[pair[b,a]]]",), "seq[out[a,b]]", 3),
    ]
    expected = [_shallow(index, index.size, root, goal, depth) for root, goal, depth in requests]
    batch = MapBatch(modules, requests)
    with pytest.raises(RuntimeError):
        batch.result(0)
    for _ in range(3):
        packed = batch.run()
        assert packed.readonly and packed[len(requests) - 1] == len(packed)
        assert [batch.result(i) for i in range(len(requests))] == expected
    with pytest.raises(IndexError):
        batch.result(-1)
    assert not MapBatch(modules, []).run()
    with pytest.raises(MemoryError):
        MapBatch(modules, requests, workspace_bytes=128).run()
    with pytest.raises(MemoryError):
        MapBatch(modules, requests, workspace_bytes=8192, decision_cells=1).run()


def test_map_batch_does_not_publish_partial_or_ambiguous_routes() -> None:
    modules: list[Module] = [
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("left", "1", Contract(("a",), "c"))),
        Declaration(Manifest("right", "1", Contract(("b",), "c"))),
    ]
    batch = MapBatch(modules, [(("a",), "c", 2), (("seq[z]", "box[seq[a]]", "box[seq[b]]"), "seq[c]", 3)])
    with pytest.raises(UnsupportedContract):
        batch.run()
    with pytest.raises(RuntimeError):
        batch.result(0)
    with pytest.raises(UnsupportedContract):
        MapBatch([Declaration(Manifest("free", "1", Contract(("?a",), "c")))], [])
    with pytest.raises(ValueError, match="ground"):
        MapBatch(modules, [((), "?t", 1)])
    with pytest.raises(ValueError, match="positive"):
        MapBatch(modules, [((), "a", 0)])


def test_map_batch_accepts_first_declared_source_without_sequence_givens() -> None:
    modules: list[Module] = [
        Declaration(Manifest("wrap", "1", Contract(("?a",), "box[?a]"))),
        Declaration(Manifest("collect", "1", Contract(("box[a]",), "seq[a]"))),
        Declaration(Manifest("convert", "1", Contract(("box[a]",), "box[b]"))),
    ]
    root = ("box[a]",)
    goal = "seq[box[b]]"
    expected = _shallow(ProducerIndex(modules), len(modules), root, goal, 4)
    batch = MapBatch(modules, [(root, goal, 4)])
    batch.run()
    assert expected is not None and batch.result(0) == expected


def test_map_batch_finds_nested_body_and_ordinary_winner() -> None:
    modules: list[Module] = [
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("constant", "1", Contract((), "b"))),
        Declaration(Manifest("collect", "1", Contract(("seq[b]",), "target"))),
    ]
    requests = [
        (("seq[seq[a]]",), "seq[seq[b]]", 3),
        (("box[seq[a]]",), "target", 4),
        (("box[seq[a]]",), "target", 3),
    ]
    index = ProducerIndex(modules)
    expected = [_shallow(index, index.size, root, goal, depth) for root, goal, depth in requests]
    assert expected[0] is not None and expected[1] is not None and expected[2] is None
    coverage = CoverageBatch(modules, [(root, (goal,), depth) for root, goal, depth in requests])
    assert list(coverage.run())[::2] == [3, 4, 0]
    batch = MapBatch(modules, requests)
    batch.run()
    assert [batch.result(i) for i in range(len(requests))] == expected


def test_map_batch_finds_a_source_constructed_by_another_map() -> None:
    modules: list[Module] = [
        Declaration(Manifest("wrap", "1", Contract(("a",), "box[b]"))),
        Declaration(Manifest("make", "1", Contract(("box[b]",), "box[seq[a]]"))),
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("consume", "1", Contract(("seq[a]",), "box[a]"))),
    ]
    root, goal = ("box[seq[a]]",), "seq[seq[a]]"
    index = ProducerIndex(modules)
    winner = _shallow(index, index.size, root, goal, 4)
    assert isinstance(winner, Map) and isinstance(winner.source, Map)
    batch = MapBatch(modules, [(root, goal, 4)])
    batch.run()
    assert batch.result(0) == winner


@pytest.mark.parametrize("has_element", [False, True])
def test_map_batch_orders_open_applications_before_map_solutions(has_element: bool) -> None:
    modules: list[Module] = [
        Declaration(Manifest("convert", "1", Contract(("a",), "box[b]"))),
        Declaration(Manifest("wrap", "1", Contract(("?x",), "box[?x]"))),
        Declaration(Manifest("project", "1", Contract(("box[?x]",), "?x"))),
    ]
    if has_element:
        modules.insert(2, Declaration(Manifest("element", "1", Contract(("seq[?x]",), "?x"))))
    root, goal = ("box[seq[a]]",), "seq[b]"
    index = ProducerIndex(modules)
    winner = _shallow(index, index.size, root, goal, 4)
    assert isinstance(winner, Map) and winner.element == "a"
    batch = MapBatch(modules, [(root, goal, 3), (root, goal, 4)])
    batch.run()
    assert batch.result(0) is None
    assert batch.result(1) == winner
    with catch_warnings():
        simplefilter("error", RuntimeWarning)
        assert plan(modules, root, goal, 4) == winner


def test_map_planner_reuses_handles_with_changing_inputs_and_goals() -> None:
    modules: list[Module] = [
        Declaration(Manifest("unwrap", "1", Contract(("box[?x]",), "?x"))),
        Declaration(Manifest("convert", "1", Contract(("a",), "b"))),
    ]
    planner = MapPlanner(modules, ["seq[b]", "box[seq[a]]", "a", "seq[missing]", "a"])
    handle = planner.type_handle
    groups: list[list[tuple[tuple[str, ...], str, int]]] = [
        [(("box[seq[a]]",), "seq[b]", 3), (("a",), "seq[missing]", 4)],
        [(("a",), "a", 1), ((), "seq[b]", 2), (("box[seq[a]]",), "seq[b]", 3)],
        [],
    ]
    for group in groups:
        givens, bounds = array("q"), array("q")
        for root, goal, depth in group:
            givens.extend(handle(t) for t in root)
            bounds.extend((len(givens), handle(goal), depth))
        packed = planner.run(memoryview(givens).toreadonly(), memoryview(bounds).toreadonly())
        reference = MapBatch(modules, group)
        reference.run()
        assert packed.readonly
        if group:
            assert packed[len(group) - 1] == len(packed)
        assert [planner.result(i) for i in range(len(group))] == [
            reference.result(i) for i in range(len(group))]
        with pytest.raises(IndexError):
            planner.result(len(group))


def test_map_planner_does_not_publish_failed_rows() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    planner = MapPlanner([], ["a"])
    givens = array("q", [0, 0])
    requests = array("q", [1, 0, 1, 2, 0, 1])
    planner.run(givens, requests)
    assert planner.result(1) == Given("a")
    for bad in ([1, 0, 1, 2, 1, 1], [1, 0, 1, 2, -1, 1],
                [1, 0, 1, 2, 0, 0], [3, 0, 1, 2, 0, 1], [2, 0]):
        with pytest.raises(kernel.PlanningError):
            planner.run(givens, array("q", bad))
        with pytest.raises(RuntimeError):
            planner.result(0)
    invalid_givens = array("q", [0, 1])
    with pytest.raises(kernel.PlanningError):
        planner.run(invalid_givens, requests)
    with pytest.raises(RuntimeError):
        planner.result(0)
    with pytest.raises(MemoryError):
        MapPlanner([], ["a"], workspace_bytes=0).run(givens, requests)
    with pytest.raises(ValueError, match="ground"):
        MapPlanner([], ["?x"])


def test_map_planner_grows_native_input_workspace_within_budget() -> None:
    givens = array("q", [0]) * 300
    bounds = array("q", [len(givens), 0, 1])
    planner = MapPlanner([], ["a"])
    planner.run(givens, bounds)
    assert planner.result(0) == Given("a")
    with pytest.raises(MemoryError):
        MapPlanner([], ["a"], workspace_bytes=8192).run(givens, bounds)


def test_indexed_map_respects_every_route_output_boundary() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    scratch = tuple(array("q", [0]) * 256 for _ in range(5))

    def run(output: memoryview) -> int:
        return int(kernel.map_indexed_batch(
            [0, 0, 1, 1], [-1, 2, -1, 1, 0, 3, -1, -1], [3, 5, 8],
            [2, 3, 0, 3, 1, 0], [3, 5, 6], [0, 2], [1, 1, 3, 2, 2, 1],
            4096, *scratch, output,
        ))

    # A nested route followed by a given exercises headers, bindings and child ordinals.
    reference = array("q", [0]) * 64
    used = run(memoryview(reference))
    assert 0 < reference[0] < reference[1] == used
    for capacity in range(used):
        output = array("q", [-99]) * (used + 1)
        with pytest.raises(kernel.PlanningError) as failure:
            run(memoryview(output)[:capacity])
        assert failure.value.code == 4
        assert all(word == -99 for word in output[capacity:])
    exact = array("q", [0]) * used
    assert run(memoryview(exact)) == used
    assert exact == reference[:used]


def test_map_planner_rejects_malformed_registered_terms() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    buffers = tuple(array("q", [0]) * 64 for _ in range(6))
    for types, limits, givens, request in [
        ([0, 1], [2], [0], [1, 0, 1]),
        ([-1], [1], [0], [1, 0, 1]),
        ([0], [3], [0], [1, 0, 1]),
        ([0, 1], [1, 0], [1], [1, 0, 1]),
        ([0, 1], [1, 2], [1], [1, 0, 1]),
    ]:
        with pytest.raises(kernel.PlanningError):
            kernel.map_indexed_batch([0, 1], [1, -1, -1], [3], types, limits,
                                     givens, request, 512, *buffers)


def test_map_batch_validates_program_and_every_request_boundary() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    for program, ends, bounds, code in [
        ([2, -1, -1], [3], [1, 1], 2),
        ([2, -1, -1], [3], [2, 1, 3], 2),
        ([2, -1, -1], [3], [1, 0, 3, 1, 1, 3], 2),
        ([2, -1, -1], [3], [1, 1, 0], 1),
        ([-1, 0, 2, -1, -1], [2, 5], [1, 1, 1], 1),
        ([0, -1, 2, -1, -1], [2, 5], [1, 1, 1], 1),
        ([2, -1, 0], [3], [1, 1, 1], 1),
    ]:
        with pytest.raises(kernel.PlanningError) as failed:
            kernel.map_batch([0, 0, 1], program, ends, [0], [1], bounds, 64,
                             *(array("q", [0]) * 64 for _ in range(5)))
        assert failed.value.code == code
