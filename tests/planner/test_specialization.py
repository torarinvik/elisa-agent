"""Native instantiation of output-determined declarations."""

from array import array
from dataclasses import dataclass
from random import Random

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.optimize import GroundPlanner, _reference_min, _reference_pareto, plan_min, plan_pareto
from nca.planner import Apply, Given
from nca.router import infer

pytestmark = pytest.mark.skipif(native.load("planning") is None, reason="native planner disabled")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot execute an expert")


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
        plan_min([module], available, "a", 1, fuel=10, max_specialization_bytes=128)
    with pytest.raises(ValueError, match="output-determined"):
        GroundPlanner([module], ("seq[a]",), goals=("seq[b]",), specialization_fuel=3)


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
