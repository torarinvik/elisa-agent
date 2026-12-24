"""Differential checks for native route charging and evidence projection."""

from array import array
from dataclasses import dataclass
from random import Random

import pytest

from nca import native
from nca.abi import Calls, Contract, Demand, Manifest
from nca.evidence import RiskProgram, rates, route_risk
from nca.planner import Apply, Given, Map, Plan, RoutePlanner, RouteRequests

pytestmark = pytest.mark.skipif(native.load("planning") is None, reason="native planner disabled")


@dataclass
class Expert:
    manifest: Manifest
    identity: str | None

    def invoke(self) -> None:
        raise AssertionError("risk evaluation must never invoke an expert")


def test_shared_children_and_unknowns() -> None:
    leaf = Expert(Manifest("leaf", "1", Contract(("a",), "b")), "leaf")
    join = Expert(Manifest("join", "1", Contract(("b", "b"), "c", ((("a",), "b"),)),
                           calls=(Calls(.5, .25),)), "join")
    shared = Apply(leaf, (Given("a"),))
    route = Map("a", Apply(join, (shared, shared), (shared,)), Given("seq[a]"))
    program = RiskProgram([route])
    assert program.identities == ("join", "leaf")
    assert list(program.counts(4)) == [4., 14.]
    result = array("d", [99.]) * 3
    assert program.evaluate([0, 1, 4], [.25, .125], out=result) is result
    assert list(result) == [0., .59375, 2.75]
    assert list(program.evaluate([0, 4], program.pack({"join": 0.}))) == [-1., -1.]
    assert list(program.evaluate([1, 4], [.25, .125, -1., 0.])) == [.59375, -1.]
    join.manifest = Manifest("join", "1", join.manifest.contract)
    assert list(RiskProgram([route]).evaluate([4], [.25, .125])) == [-1.]
    assert program.evaluate([4], [.25, .125])[0] == 2.75


def test_native_charges_match_recursive_sums() -> None:
    rng = Random(614)
    routes: list[Plan] = [Given("a")]
    bounds = {str(i): rng.random() for i in range(7)}
    for index in range(40):
        args = tuple(rng.choice(routes) for _ in range(rng.randrange(4)))
        slots = tuple(rng.choice(routes) for _ in range(rng.randrange(3)))
        contract = Contract(("a",) * len(args), "a", ((("a",), "a"),) * len(slots))
        calls = tuple(Calls(rng.random(), rng.random()) for _ in slots)
        module = Expert(Manifest(str(index), "1", contract, calls=calls), str(index % 7))
        routes.append(Apply(module, args, slots))
    program = RiskProgram(routes)
    lengths = [0, 1, 5, 9]
    values = program.evaluate(lengths, program.pack(bounds))
    assert list(values) == [route_risk(r, rates(bounds, n), n) for n in lengths for r in routes]
    with pytest.raises(ValueError, match="one route"):
        program.counts(1)


def test_deep_routes_and_cycle_rejection() -> None:
    module = Expert(Manifest("step", "1", Contract(("a",), "a")), "step")
    route: Plan = Given("a")
    for _ in range(4096):
        route = Apply(module, (route,))
    program = RiskProgram([route])
    assert program.evaluate([2], [.125])[0] == 512.
    assert program.counts(2)[0] == 4096.
    object.__setattr__(route, "args", (route,))
    with pytest.raises(ValueError, match="cyclic"):
        RiskProgram([route])


def test_what_an_answer_depends_on_is_charged_through_deep_routes() -> None:
    module = Expert(Manifest("step", "1", Contract(("a",), "a")), "step")
    route: Plan = Given("a")
    for _ in range(100_000):
        route = Apply(module, (route,))
    assert route_risk(route, lambda _: 2.**-20, relevant=True) == 100_000 * 2.**-20


def test_shared_steps_are_followed_once_for_each_part_that_matters() -> None:
    """The ways through the route double at each of its steps."""
    class Joined(Expert):
        def decides(self, place: int, demand: Demand) -> Demand:
            asked.append(place)
            return frozenset({"left" if place else "right"})

    asked: list[int] = []
    module = Joined(Manifest("join", "1", Contract(("a", "a"), "a"), effects=frozenset()), "join")
    route: Plan = Given("a")
    for _ in range(200):
        route = Apply(module, (route, route))
    assert route_risk(route, lambda _: .5, relevant=True) == .5 * (2.**200 - 1)
    assert len(asked) == 2 + 4 * 199


@pytest.mark.parametrize("relevant", [False, True])
def test_a_rate_that_is_none_is_refused(relevant: bool) -> None:
    route = Apply(Expert(Manifest("step", "1", Contract(("a",), "a")), "step"), (Given("a"),))
    for wrong in (-.5, float("nan"), float("inf")):
        with pytest.raises(ValueError, match="out of range"):
            route_risk(route, lambda _, rate=wrong: rate, relevant=relevant)
    assert route_risk(route, lambda _: None, relevant=relevant) is None
    object.__setattr__(route, "args", (route,))
    with pytest.raises(ValueError, match="cyclic"):
        route_risk(route, lambda _: .5, relevant=relevant)


def test_charges_feed_variable_risk_search() -> None:
    modules = [Expert(Manifest(str(i), "1", Contract((), "a"), cost=float(i + 1)), str(i))
               for i in range(3)]
    program = RiskProgram.for_modules(modules)
    lengths = [1, 2, 3]
    rows = program.evaluate(lengths, [.125, .25, .5, .5, -1., .125, .25, .5, .25])
    prices = RoutePlanner.available(modules).prices(RouteRequests([((), "a")]), lengths, 2, rates=rows, max_error=.125)
    assert list(prices.ends) == [1, 2, 2] and list(prices.costs) == [1., 3.]


def test_native_charge_validation_and_empty_graph() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    program = RiskProgram([Given("a")])
    assert list(program.evaluate([0, 2], [])) == [0., 0.]
    assert not RiskProgram([]).evaluate([1, 2], [])
    assert not program.evaluate([], [])
    for width, source, inputs, bounds in [
        (0, 0, [], []), (0, -1, [0], []), (0, -1, [-1], []),
        (1, -4, [], [0.]), (1, -(2**63), [], [0.]), (1, -3, [], []),
        (1, -3, [], [-2.]), (1, -3, [], [float("nan")]), (1, -3, [], [float("inf")]),
    ]:
        output = array("d", [7.])
        with pytest.raises(kernel.PlanningError):
            kernel.route_bounds(width, [source], [0], [len(inputs)], inputs, [0.] * len(inputs),
                                [0.] * len(inputs), [0], [1], bounds, output)
        assert list(output) == [7.]
    with pytest.raises(kernel.PlanningError):
        program.evaluate([-1], [])
    with pytest.raises(kernel.PlanningError):
        program.evaluate([1], [], out=array("d"))


def test_export_rates_charge_requirements_only_at_the_call_site() -> None:
    from nca.objects import Composite
    from nca.packages import Export

    leaf = Expert(Manifest("leaf", "1", Contract(("a",), "b")), "leaf")
    source = Expert(Manifest("source", "1", Contract(("x",), "seq[a]")), "source")
    sink = Expert(Manifest("sink", "1", Contract(("seq[b]",), "y")), "sink")
    spec = Composite("nested", "1", (), requires=((("a",), "b"),),
                     exports=(Contract(("x",), "y"),))
    package = Export(spec, 0, [source, sink])
    planner = RoutePlanner.available([leaf, package])
    lengths = [0, 1, 5]
    direct = RiskProgram.for_modules(planner.modules)
    bounds = {"source": .25, "sink": .125, "leaf": .0625}
    rows = direct.evaluate(lengths, direct.pack(bounds))
    assert list(rows) == [.0625, .375] * 3
    prices = planner.prices(RouteRequests([(("x",), "y")]), lengths, 5, rates=rows, max_error=.5)
    assert list(prices.ends) == [1, 2, 2]
    complete = RiskProgram([prices.options(0, 1)[0][0]])
    assert list(complete.evaluate(lengths, complete.pack(bounds))) == [.375, .4375, .6875]
    assert dict(zip(complete.identities, complete.counts(5), strict=True)) == {
        "source": 1., "sink": 1., "leaf": 5.}
    del bounds["sink"]
    assert list(direct.evaluate([1], direct.pack(bounds))) == [.0625, -1.]
