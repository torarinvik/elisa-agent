"""The Elisa planner against the reference search, over random libraries and requests."""

import math
from dataclasses import dataclass
from random import Random

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.index import ProducerIndex
from nca.optimize import _reference_min, _reference_pareto, plan_min, plan_pareto
from nca.planner import Given, _shallow, plan, plan_stable_indexed, route_planner
from nca.planner.requests import bound_route
from nca.planner.route_planner import RoutePlanner, contract_text

pytestmark = pytest.mark.skipif(native.load("planner") is None, reason="native planner disabled")


@dataclass
class Declaration:
    manifest: Manifest

    def invoke(self) -> None:
        raise AssertionError("planning cannot execute an expert")


def declared(contract: Contract, name: str = "only", cost: float = 1.0) -> Module:
    return Declaration(Manifest(name, "1", contract, cost))


def random_type(rng: Random, variables: list[str], depth: int = 1) -> str:
    draw = rng.random()
    if variables and draw < 0.45:
        return "?" + rng.choice(variables)
    if depth and draw < 0.7:
        return f"seq[{random_type(rng, variables, depth - 1)}]"
    if depth and draw < 0.78:
        return f"pair[{random_type(rng, variables, depth - 1)},{random_type(rng, variables, depth - 1)}]"
    return rng.choice("abcde"[:rng.choice((3, 5))])


def random_library(rng: Random, polymorphic: float, slotted: float) -> list[Module]:
    modules: list[Module] = []
    for number in range(rng.randint(1, 7)):
        variables = rng.sample("xyz", rng.randint(1, 2)) if rng.random() < polymorphic else []

        def types(least: int, most: int) -> tuple[str, ...]:
            return tuple(random_type(rng, variables) for _ in range(rng.randint(least, most)))

        slots = tuple((types(0, 2), *types(1, 1)) for _ in range(rng.randint(1, 2))) if rng.random() < slotted else ()
        calls = tuple(Calls(rng.random(), rng.choice((0.0, 0.5))) for _ in slots)
        modules.append(Declaration(Manifest(
            str(number), "1", Contract(types(0, 3), random_type(rng, variables), slots),
            rng.choice((0.0, 1.0, 2.0, rng.random())), calls, calls[::-1] if rng.random() < 0.5 else None)))
    return modules


def random_request(rng: Random, modules: list[Module]) -> tuple[tuple[str, ...], str, frozenset[int]]:
    available = tuple(random_type(rng, []) for _ in range(rng.randint(0, 3)))
    goal = rng.choice(modules).manifest.contract.output if rng.random() < 0.6 else random_type(rng, [], 2)
    for variable in "xyz":
        goal = goal.replace("?" + variable, rng.choice("abc"))
    return available, goal, frozenset(k for k in range(len(available)) if rng.random() < 0.3)


@pytest.mark.parametrize("general", [False, True])
def test_the_shortest_prefix_with_a_route_is_found_in_a_longer_library(
        general: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    """Where the least prefix that may have a route has one, where only the first route's has, and in between."""
    rng, between = Random(7), 0
    names = [f"t{k}" for k in range(12)]
    for _ in range(4 if general else 12):
        steps = [(rng.randrange(9), rng.randint(1, 3)) for _ in range(36)]
        contracts = [Contract((names[k],), f"seq[{names[k + far]}]" if rng.random() < 0.2 else names[k + far])
                     for k, far in steps]
        if general:
            contracts[rng.randrange(36)] = Contract(("seq[?x]",), "?x")
            contracts[rng.randrange(36)] = Contract(("?x",), "box[?x]")
        modules = [declared(contract, f"m{k}") for k, contract in enumerate(contracts)]
        found, reference = ProducerIndex(modules), ProducerIndex(modules)
        for _ in range(10):
            request = ((rng.choice(names[:4]),), rng.choice([*names[4:], "seq[t9]", "box[t6]"]), rng.randint(3, 7))
            route = plan_stable_indexed(found, *request)
            with monkeypatch.context() as patch:
                patch.setenv("NCA_NATIVE", "0")
                assert route == plan_stable_indexed(reference, *request)
                first = plan(modules, *request)
            between += route is not None and route != first
        assert found.routes == reference.routes
    assert between > (1 if general else 5)


@pytest.mark.parametrize(("polymorphic", "slotted", "seed"), [(0.0, 0.0, 1), (0.0, 0.3, 2), (0.4, 0.3, 3), (0.8, 0.2, 4)])
def test_routes_are_those_of_the_reference_search_as_modules_are_installed(
        polymorphic: float, slotted: float, seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    rng = Random(seed)
    routes = 0
    for _ in range(250):
        modules = random_library(rng, polymorphic, slotted)
        requests = [(*random_request(rng, modules), rng.randint(1, 3)) for _ in range(4)]
        cut = rng.randint(0, len(modules))
        found, reference = ProducerIndex(modules[:cut]), ProducerIndex(modules[:cut])
        for later in ((), modules[cut:]):
            for module in later:
                found.append(module)
                reference.append(module)
            for available, goal, required, fuel in requests:
                expected = _shallow(reference, reference.size, available, goal, fuel, required)
                assert plan(found.modules, available, goal, fuel, required) == expected
                with monkeypatch.context() as patch:
                    patch.setenv("NCA_NATIVE", "0")
                    stable = plan_stable_indexed(reference, available, goal, fuel, required)
                assert plan_stable_indexed(found, available, goal, fuel, required) == stable
                routes += stable is not None
        assert found.routes == reference.routes
    assert routes > 150


@pytest.mark.parametrize(("polymorphic", "slotted", "seed"), [(0.0, 0.0, 5), (0.0, 0.3, 6), (0.5, 0.3, 7)])
def test_prices_are_those_of_the_reference_recursions(polymorphic: float, slotted: float, seed: int) -> None:
    rng = Random(seed)
    options = 0
    for _ in range(250):
        modules = random_library(rng, polymorphic, slotted)
        errors = {m.manifest.ref: rng.choice((None, 0.0, 0.1, 0.25, rng.random())) for m in modules}
        for _ in range(2):
            available, goal, required = random_request(rng, modules)
            length, fuel, expected = rng.choice((0, 1, 7)), rng.randint(1, 3), rng.random() < 0.5
            assert plan_min(modules, available, goal, length, fuel, expected, required) == _reference_min(
                modules, available, goal, length, fuel, expected, required)
            frontier = plan_pareto(modules, available, goal, length, lambda m: errors[m.manifest.ref], fuel,
                                   expected, required)
            assert frontier == _reference_pareto(
                modules, available, goal, length, lambda m: errors[m.manifest.ref], fuel, expected, required)
            options += len(frontier)
    assert options > 60


def test_routes_stay_the_same_once_a_planner_lets_go_of_what_it_worked_out() -> None:
    """So many different requests that what was worked out for them is dropped on the way."""
    rng = Random(11)
    types = [f"t{k}" for k in range(120)]
    modules = [declared(Contract((rng.choice(types),), rng.choice(types)), f"m{k}") for k in range(300)]
    index = ProducerIndex(modules)
    requests = list(dict.fromkeys((tuple(rng.sample(types, 3)), rng.choice(types)) for _ in range(9000)))
    routes = [plan_stable_indexed(index, *request, 6) for request in requests]
    index.routes.clear()
    for place in rng.sample(range(len(requests)), 300):
        assert plan_stable_indexed(index, *requests[place], 6) == routes[place]
        assert plan_stable_indexed(ProducerIndex(modules), *requests[place], 6) == routes[place]
    assert sum(route is not None for route in routes) > 5000


@pytest.mark.parametrize("native_search", ["1", "0"])
def test_a_route_may_need_a_later_module_that_it_does_not_use(
        native_search: str, monkeypatch: pytest.MonkeyPatch) -> None:
    """The route uses the first and third module. That a map may run over ``a`` is known from the fourth."""
    monkeypatch.setenv("NCA_NATIVE", native_search)
    contracts = [Contract((), "seq[?y]"), Contract(("e", "?y"), "seq[?z]"), Contract(("seq[a]", "?z", "?z"), "?y"),
                 Contract(("c", "seq[a]"), "seq[a]")]
    modules = [declared(contract, f"m{k}") for k, contract in enumerate(contracts)]
    index = ProducerIndex(modules)
    assert plan(modules[:3], (), "b", 3) is None
    assert plan_stable_indexed(index, (), "b", 3) == plan(modules, (), "b", 3) is not None
    assert index.routes[(), "b", 3, frozenset()][0] == 4


def test_a_call_of_a_named_module_is_the_one_the_reference_plans(monkeypatch: pytest.MonkeyPatch) -> None:
    """Also with slots, whose routes are stable, and where the module does not fit the request."""
    rng, routes, through_slots = Random(5), 0, 0
    for _ in range(150):
        modules = random_library(rng, 0.5, 0.6)
        index = ProducerIndex(modules)
        for module in modules:
            contract = module.manifest.contract
            kinds = {variable: rng.choice(("a", "b")) for variable in contract.variables}
            instance = contract.instance(tuple(sorted(kinds.items())))
            inputs = instance.inputs if rng.random() < 0.8 else ("a",) * len(instance.inputs)
            fuel = rng.randint(1, 4)
            found = bound_route(module, inputs, instance.output, index, fuel)
            with monkeypatch.context() as reference:
                reference.setenv("NCA_NATIVE", "0")
                assert found == bound_route(module, inputs, instance.output, ProducerIndex(modules), fuel)
            routes += found is not None
            through_slots += found is not None and bool(contract.slots)
    assert routes > 100 and through_slots > 10


def test_a_prefix_keeps_its_closure_when_a_consumer_is_installed() -> None:
    """Results are kept per prefix, so a module after it must not change them (Theorem 12.18)."""
    wrap, use = declared(Contract(("?x",), "box[?x]")), declared(Contract(("box[a]",), "b"))
    for modules in ([wrap], [wrap, use]):
        index = ProducerIndex(modules)
        assert index.reachable((), 1) == frozenset() and index.depths((), 1) == {}


def test_a_request_over_its_limits_is_refused_and_leaves_the_planner_usable(monkeypatch: pytest.MonkeyPatch) -> None:
    modules = [declared(Contract((f"t{k}",), f"t{k + 1}"), str(k)) for k in range(300)]
    kernel = native.load("planner")
    assert kernel is not None
    for limit in ("MOST_NESTED", "MOST_STEPS"):
        with monkeypatch.context() as patch:
            patch.setattr(route_planner, limit, 100)
            planner = RoutePlanner(kernel, modules)
        for _ in range(2):
            with pytest.raises(kernel.PlannerError, match="Exceeded"):
                planner.shallow(("t0",), "t300", 400, frozenset())
            assert planner.shallow(("t290",), "t300", 400, frozenset()) == plan(modules, ("t290",), "t300", 20)
    assert plan(modules, ("t0",), "t300", 301) is not None and plan(modules, ("t0",), "t300", 300) is None


def test_contracts_are_installed_together_or_not_at_all() -> None:
    kernel = native.load("planner")
    assert kernel is not None
    planner = kernel.create(1000, 100)
    for text, slots in ((b"a -> b\na b", 0), (b"a -> b\n a -> b", 0), (b"a -> b\na  b -> c", 0), (b"a -> b ", 0),
                        (b"a ->", 0), (b"-> seq[", 0), (b"(a -> b -> c", 1), (b"a -> b c", 0), (b"a -> b[]", 0)):
        with pytest.raises(kernel.PlannerError, match="Malformed"):
            kernel.install(planner, text, [1.0] * (text.count(b"\n") + 1), [0.0] * 4 * slots)
    with pytest.raises(kernel.PlannerError, match="Price"):
        kernel.install(planner, b"(a -> b) a -> b", [1.0], [])
    assert kernel.install(planner, b"(a ?x -> b) ( -> seq[?x]) ?x -> c\n-> d", [1.0, 2.0], [0.0] * 8) == 2
    with pytest.raises(kernel.PlannerError, match="Unknown"):
        kernel.shallow(planner, b"a -> d", 1, 3, [1])


def test_contracts_are_written_with_their_slots_first() -> None:
    assert contract_text(Contract(("seq[?a]",), "seq[?b]", ((("?a",), "?b"), ((), "c")))) == (
        "(?a -> ?b) (-> c) seq[?a] -> seq[?b]")


def test_a_price_that_is_no_number_is_left_to_the_reference_recursion() -> None:
    free = declared(Contract((), "a"), cost=math.nan)
    with pytest.warns(RuntimeWarning, match="Python search .a price"):
        found = plan_min([free], (), "a", 1)
    assert found is not None and math.isnan(found[1])
    assert plan([free], ("a",), "a") == Given("a")
