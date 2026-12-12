"""Position-sensitive shallow and stable planning across scoped graphs."""

from array import array
from dataclasses import dataclass
from random import Random

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.index import ProducerIndex
from nca.planner import Apply, Given, Map, _plan, _shallow
from nca.planner.ground import GroundPlanner

pytestmark = pytest.mark.skipif(native.load("planning") is None, reason="native planner disabled")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot invoke an expert")


def test_duplicate_arguments_differential() -> None:
    rng = Random(942)
    kinds = ("a", "b", "c", "seq[a]", "seq[b]")
    for _ in range(80):
        available = ("a", "a", "b", "seq[a]")
        required = frozenset(i for i in range(4) if rng.randrange(3) == 0)
        modules: list[Module] = [Declaration(Manifest("pair", "1", Contract(("a", "a"), "c")))]
        for i in range(6):
            args = tuple(rng.choices(kinds, k=rng.randrange(3)))
            slots = ((("a", "a"), "c"),) if rng.randrange(5) == 0 else ()
            modules.append(Declaration(Manifest(str(i), "1", Contract(args, rng.choice(kinds), slots),
                                                calls=(Calls(1., 0.),) if slots else ())))
        rng.shuffle(modules)
        graph = GroundPlanner(modules, available, goals=kinds, required=required)
        index = ProducerIndex(modules)
        for goal in kinds:
            fuel = rng.randrange(1, 6)
            assert graph.shallow(goal, fuel=fuel) == _shallow(
                index, index.size, available, goal, fuel, required)
            expected = next(((k, d, route) for k in range(index.size + 1)
                             for d in range(1, fuel + 1)
                             if (route := _plan(index, k, available, goal, d,
                                                required=required)) is not None), None)
            assert graph.stable(goal, fuel=fuel) == expected


def test_slot_positions_are_local_and_maps_pass_requirements_only_to_source() -> None:
    pair = Declaration(Manifest("pair", "1", Contract(("a", "a"), "c")))
    outer = Declaration(Manifest("outer", "1", Contract(("b",), "d", ((("a", "a"), "c"),)),
                                 calls=(Calls(1., 0.),)))
    graph = GroundPlanner([pair, outer], ("seq[b]", "seq[b]"), goals=("seq[d]",),
                          required=frozenset({1}))
    slot = Apply(pair, (Given("a"), Given("a", 1)))
    expected = Map("b", Apply(outer, (Given("b"),), (slot,)), Given("seq[b]", 1))
    assert graph.shallow("seq[d]") == expected
    assert graph.stable("seq[d]") == (2, 4, expected)


def test_position_order_resource_limits_and_reuse() -> None:
    triple = Declaration(Manifest("triple", "1", Contract(("a",) * 3, "b")))
    graph = GroundPlanner([triple], ("a", "a"))
    assert graph.shallow("b") == Apply(triple, (Given("a"), Given("a", 1), Given("a")))
    graph = GroundPlanner([triple], ("a",) * 70, required=frozenset({69}))
    # Three givens alone cannot consume the first three and also the last.
    assert graph.shallow("b") is None
    assert graph.stable("b") is None
    tiny = GroundPlanner([triple], ("a", "a"), max_expansion_bytes=64)
    with pytest.raises(MemoryError, match="position graph"):
        tiny.shallow("b")
    # Cost planning has no implicit position policy.
    assert tiny.solve([1]).result(0, "b") is not None


def test_position_graph_validates_indices_before_expansion() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    buffers = [array("q", [0]) * 12 for _ in range(8)]
    for required, inputs in (([0, 0], [0]), ([2], [0]), ([], [2]), ([], [-1])):
        with pytest.raises(kernel.PlanningError) as exc:
            kernel.positional(2, [2], [0, 0], required, [1], [0], [1], inputs,
                              buffers[0], bytearray(12), *buffers[1:7], [1], buffers[7], b"")
        assert exc.value.code == 1


def test_free_pattern_reuses_arguments_only_without_position_requirements() -> None:
    module = Declaration(Manifest("join", "1", Contract(("x[?a]", "x[?a]"), "goal")))
    modules = [module]
    available = ("x[t]", "x[t]")
    for required in (frozenset[int](), frozenset({1})):
        graph = GroundPlanner(modules, available, goals=("goal",), required=required,
                              specialization_fuel=3)
        result = graph.shallow("goal", fuel=3)
        assert result == _shallow(ProducerIndex(modules), 1, available, "goal", 3, required)
        assert result == Apply(module, (Given("x[t]"), Given("x[t]", 1 if required else None)),
                               binding=(("a", "t"),))
        assert graph.stable("goal", fuel=3) == (1, 2, result)
