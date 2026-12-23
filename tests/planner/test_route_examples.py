"""Requests whose first plan is easily mistaken: later depths, earlier modules, required positions and map sources.

Every route is compared with the reference search, and where it is the point of the example, written out."""

from collections.abc import Sequence
from dataclasses import dataclass
from random import Random

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module, TypeId
from nca.planner import Apply, Given, Map, Plan, RoutePlanner
from reference import planning_reference, pricing_reference

pytestmark = pytest.mark.skipif(native.load("planner") is None, reason="native planner disabled")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot execute an expert")


def declared(rules: Sequence[tuple[tuple[TypeId, ...], TypeId]], cost: float = 1.) -> list[Module]:
    return [Declaration(Manifest(str(i), "1", Contract(inputs, output), cost)) for i, (inputs, output) in enumerate(rules)]


def stable(modules: list[Module], available: tuple[TypeId, ...], goal: TypeId, fuel: int,
           required: frozenset[int] = frozenset()) -> tuple[int, Plan | None]:
    """The planner's stable route, after its shallow and its stable one were compared with the reference."""
    planner, index = RoutePlanner.available(modules), planning_reference.ProducerIndex(modules)

    def shallow(count: int) -> Plan | None:
        return next((route for depth in range(1, fuel + 1)
                     if (route := planning_reference._plan(index, count, available, goal, depth, required=required))
                     is not None), None)

    assert planner.shallow(available, goal, fuel, required) == shallow(len(modules))
    first = next((count for count in range(len(modules) + 1) if shallow(count) is not None), len(modules))
    found = planner.stable(available, goal, fuel, required)
    assert found == (first, shallow(first))
    return found


def test_an_earlier_producer_is_used_where_there_is_depth_to_spare() -> None:
    modules = declared([(("middle",), "left"), ((), "left"), ((), "middle"), (("middle",), "right"),
                        (("left", "right"), "answer")])
    middle = Apply(modules[2], ())
    answer = Apply(modules[4], (Apply(modules[0], (middle,)), Apply(modules[3], (middle,))))
    planner = RoutePlanner.available(modules)
    assert planner.shallow((), "answer", 2, set()) is None
    assert planner.shallow((), "left", 8, set()) == Apply(modules[1], ())
    assert planner.shallow((), "answer", 10**9, set()) == answer
    assert stable(modules, (), "answer", 5) == (5, answer)


def test_an_earlier_prefix_keeps_its_route_when_a_shortcut_is_installed() -> None:
    modules = declared([(("x",), "goal"), (("a",), "x"), ((), "goal")])
    route = Apply(modules[0], (Apply(modules[1], (Given("a"),)),))
    assert stable(modules, ("a",), "goal", 1) == (3, Apply(modules[2], ()))
    assert stable(modules, ("a",), "goal", 4) == (2, route)
    assert stable(modules, ("a",), "a", 1) == (0, Given("a"))
    assert stable(modules, ("a",), "goal", 0) == (3, None)


def test_a_late_helper_changes_a_binding_only_outside_the_earliest_prefix() -> None:
    modules = declared([(("x[?u]", "gate"), "goal"), (("helper",), "x[a]"), ((), "x[b]"),
                        ((), "x[a]"), (("seed",), "gate"), ((), "seed"), ((), "helper")])
    gate = Apply(modules[4], (Apply(modules[5], ()),))
    assert stable(modules, (), "goal", 4) == (
        6, Apply(modules[0], (Apply(modules[2], ()), gate), binding=(("u", "b"),)))
    assert RoutePlanner.available(modules).shallow((), "goal", 4, set()) == Apply(
        modules[0], (Apply(modules[1], (Apply(modules[6], ()),)), gate), binding=(("u", "a"),))


def test_the_first_binding_alternates_with_the_depth_where_nothing_costs() -> None:
    modules = declared([(("p[?a,?b]",), "goal"), (("p[?a,?b]",), "p[?b,?a]"), ((), "p[x,y]"), ((), "p[y,x]")], 0.)
    planner = RoutePlanner.available(modules)
    for fuel in range(2, 12):
        [(route, _, _)] = planner.priced((), "goal", fuel, set(), 1, False)
        assert (route, 0.) == pricing_reference.plan_min(modules, (), "goal", 1, fuel)
        assert isinstance(route, Apply) and route.binding[0][1] == ("x" if fuel % 2 == 0 else "y")


def test_positions_a_slot_must_not_use_are_those_of_its_own_inputs() -> None:
    pair = Declaration(Manifest("pair", "1", Contract(("a", "a"), "c")))
    outer = Declaration(Manifest("outer", "1", Contract(("b",), "d", ((("a", "a"), "c"),)), calls=(Calls(1., 0.),)))
    slot = Apply(pair, (Given("a"), Given("a", 1)))
    assert stable([pair, outer], ("seq[b]", "seq[b]"), "seq[d]", 4, frozenset({1})) == (
        2, Map("b", Apply(outer, (Given("b"),), (slot,)), Given("seq[b]", 1)))


def test_inputs_are_used_in_turn_where_a_contract_repeats_a_type() -> None:
    triple = declared([(("a",) * 3, "b")])
    assert stable(triple, ("a", "a"), "b", 2)[1] == Apply(triple[0], (Given("a"), Given("a", 1), Given("a")))
    # Three uses cannot be the first three of 70 and also the last.
    assert stable(triple, ("a",) * 70, "b", 2, frozenset({69}))[1] is None
    # A free variable takes the first input twice unless the second is required.
    free = declared([(("x[?a]", "x[?a]"), "goal")])
    for required in (frozenset[int](), frozenset({1})):
        assert stable(free, ("x[t]", "x[t]"), "goal", 3, required)[1] == Apply(
            free[0], (Given("x[t]"), Given("x[t]", 1 if required else None)), binding=(("a", "t"),))


def test_competing_producers_keep_the_reference_order_with_required_positions() -> None:
    rng, found = Random(3817), 0
    for trial in range(24):
        rules: list[tuple[tuple[TypeId, ...], TypeId]] = [
            (("x[?u]", "y[?v]", "z[?u]"), "goal"), (("x[?u]",), "middle"), (("seed",), "helper"), (("other",), "extra")]
        for name in ("x[a]", "x[b]", "y[a]", "y[b]", "z[a]", "z[b]"):
            rules.extend([(rng.choice([("helper",), ("middle",), ("extra",)]), name),
                          (rng.choice([("seed",), ("other",), ()]), name)])
        rng.shuffle(rules)
        required = (frozenset[int](), frozenset({1}), frozenset({0, 2}))[trial % 3]
        for fuel in (2, 3, 4, 5):
            found += stable(declared(rules), ("seed", "seed", "other"), "goal", fuel, required)[1] is not None
    assert found > 30


@pytest.mark.parametrize("layers", [1, 2, 3])
def test_a_sequence_found_at_the_last_depth_is_no_source_to_map_over(layers: int) -> None:
    modules = declared([(("box[?x]",), "?x"), (("a",), "b"), (("seq[b]",), "target")])
    root = ("box[" * layers + "seq[a]" + "]" * layers,)
    for goal, least in (("seq[a]", layers + 1), ("seq[b]", layers + 2), ("target", layers + 3)):
        for fuel in range(1, layers + 5):
            assert (stable(modules, root, goal, fuel, frozenset({0}))[1] is not None) == (fuel >= least)


def test_competing_map_sources_keep_the_reference_order() -> None:
    unwrap, second = (("box[?x]",), "?x"), (("b",), "c")
    assert stable(declared([unwrap, (("a",), "b"), second]), ("seq[a]",), "seq[c]", 4)[1] is not None
    # Declared outputs follow givens, in the order of installation where several bodies succeed at one depth.
    third, fourth = (("seq[a]",), "seq[d]"), (("d",), "c")
    for rules in ([unwrap, (("seq[a]",), "seq[b]"), second, third, fourth],
                  [unwrap, third, second, (("seq[a]",), "seq[b]"), fourth]):
        assert stable(declared(rules), ("seq[a]",), "seq[c]", 3)[1] is not None
    # Of two sources that only a free variable makes, the first by name comes first.
    for elements in (("b", "d"), ("d", "b")):
        inputs = ("seq[a]", *(f"box[seq[{x}]]" for x in elements))
        winner = stable(declared([unwrap, second, fourth]), inputs, "seq[c]", 3)[1]
        assert isinstance(winner, Map) and winner.element == "b"


def test_a_body_without_inputs_fills_a_nested_map() -> None:
    assert stable(declared([(("box[?x]",), "?x"), ((), "b")]), ("seq[seq[a]]",), "seq[seq[b]]", 3)[1] is not None


def test_nodes_that_plans_share_are_one_object_and_are_charged_for_each_use() -> None:
    modules = declared([(("a",), "b"), (("b",), "c"), (("b", "c"), "d")])
    [(route, cost, _)] = RoutePlanner.available(modules).priced(("a",), "d", 4, set(), 1, False)
    assert cost == 4.
    assert isinstance(route, Apply) and isinstance(route.args[1], Apply)
    assert route.args[0] is route.args[1].args[0]
