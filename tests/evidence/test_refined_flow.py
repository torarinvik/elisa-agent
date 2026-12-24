"""Refined values and the rates of the experts that they reach (§29.7), judged by running the routes."""
from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from math import comb
from random import Random
from typing import Any

import pytest

from nca.abi import Calls, Contract, Manifest, Message, Module, TypeId, seq_type
from nca.evidence import route_risk
from nca.objects import Constructor
from nca.packages import Export, Requirement, Upcast, _affine, charge
from nca.planner import Apply, Given, Map, Plan
from nca.runtime import execute
from nca.workspace import Workspace

GENERAL = Constructor("record", "1.0.0", 0, "A hypothetical general value.")
NARROW = Constructor("narrow-record", "1.0.0", 0, "A hypothetical narrower value.", (GENERAL.ref,))
WIDE, FINE = GENERAL.type(), NARROW.type()
MANY = {WIDE: seq_type(WIDE), FINE: seq_type(FINE)}
UPCAST = Upcast(NARROW, 0)
SLOT = ((WIDE,), WIDE)


@dataclass(frozen=True)
class Made:
    """A value that remembers the type that it was made as."""

    type_id: TypeId


@dataclass
class World:
    """What is true of the experts, and how often what a run invoked fails."""

    length: int
    rates: dict[str, float] = field(default_factory=dict)
    factors: dict[tuple[str, tuple[TypeId, ...]], float | None] = field(default_factory=dict)
    failing: list[float] = field(default_factory=list)

    def value(self, type_id: TypeId) -> Any:
        inner = next((one for one, many in MANY.items() if many == type_id), None)
        return Made(type_id) if inner is None else [Made(inner)] * self.length

    def rate(self, module: Module) -> float:
        return self.rates[module.manifest.module_id]

    def shift(self, module: Module, types: tuple[TypeId, ...]) -> float | None:
        return self.factors.get((module.manifest.module_id, types))


def made_as(value: Any, declared: TypeId) -> TypeId:
    if not isinstance(value, list):
        return value.type_id
    return seq_type(value[0].type_id) if value else declared


class Expert:
    """Fails more often on refined values: by its certificate, and always where nobody vouches for it."""

    def __init__(self, world: World, name: str, inputs: tuple[TypeId, ...], output: TypeId, slots: int = 0,
                 hands_on: bool = False) -> None:
        self.world, self.hands_on = world, hands_on
        self.manifest = Manifest(name, "1.0.0", Contract(inputs, output, (SLOT,) * slots),
                                 calls=(Calls(2.0, 0.0),) * slots, effects=frozenset())

    def invoke(self, *values: Any) -> Any:
        inputs = self.manifest.contract.inputs
        fillings, given = values[:len(values) - len(inputs)], values[len(values) - len(inputs):]
        own = next((value for value, declared in zip(given, inputs) if self.hands_on and declared == WIDE), Made(WIDE))
        answers = [filling(own) for filling in fillings for _ in range(2)]
        types = tuple(made_as(value, declared) for value, declared in zip(given, inputs, strict=True))
        factor = 1.0 if types == inputs else self.world.shift(self, types)
        if any(answer.type_id != WIDE for answer in answers):
            factor = None
        self.world.failing.append(1.0 if factor is None else min(1.0, factor * self.world.rate(self)))
        return self.world.value(self.manifest.contract.output)


class Package(Export):
    def __init__(self, world: World, name: str, inputs: tuple[TypeId, ...], output: TypeId, slots: int,
                 route: Callable[[Sequence[Requirement]], Plan]) -> None:
        self.world, self.budget, self.kernel = world, 100_000, None  # type: ignore[assignment]
        self.requirements = [Requirement(name, "1.0.0", place, SLOT) for place in range(slots)]
        self.route = route(self.requirements)
        counts = [_affine(lambda at, r=r: charge(self.route, at, lambda m: float(m is r))) for r in self.requirements]
        self.manifest = Manifest(name, "1.0.0", Contract(inputs, output, (SLOT,) * slots), effects=frozenset(),
                                 calls=tuple(c for c in counts if c is not None) if all(counts) else ())

    def invoke(self, *values: Any) -> Any:
        """A package that is vouched for fails its factor times as often as on values such as it was measured on."""
        world, count = self.world, len(self.requirements)
        inputs = self.manifest.contract.inputs
        types = tuple(made_as(value, declared) for value, declared in zip(values[count:], inputs, strict=True))
        factor = None if types == inputs else world.shift(self, types)
        if factor is None:
            return super().invoke(*values)
        around = world.failing

        def outside(filling: Callable[..., Any]) -> Callable[..., Any]:
            def run(*given: Any) -> Any:
                inside, world.failing = world.failing, around
                try:
                    return filling(*given)
                finally:
                    world.failing = inside
            return run

        world.failing = []
        answer = super().invoke(*map(outside, values[:count]), *values[count:])
        world.failing = around
        around.append(min(1.0, factor * route_risk(self.route, world.rate, world.length)))  # type: ignore[operator]
        return answer


def failures(world: World, plan: Plan) -> list[float]:
    """How often each invocation of one run fails."""
    world.failing = []
    given = [Message(type_id, world.value(type_id), "input") for type_id in (WIDE, FINE, *MANY.values())]
    execute(plan, given, Workspace(), 1_000_000)
    return world.failing


class Routes:
    """Random routes of every form, and experts for them."""

    def __init__(self, random: Random, world: World) -> None:
        self.random, self.world, self.count = random, world, 0

    def name(self, inputs: int) -> str:
        self.count += 1
        name = f"expert-{self.count}"
        self.world.rates[name] = self.random.random() * 0.05
        choices = (WIDE, FINE, *MANY.values())
        kinds: list[tuple[TypeId, ...]] = [()]
        for _ in range(inputs):
            kinds = [(*kind, type_id) for kind in kinds for type_id in choices]
        for kind in kinds:
            self.world.factors[name, kind] = self.random.choice([None, 1.0, 2.0, 5.0, 5.0])
        return name

    def plan(self, output: TypeId, given: tuple[TypeId, ...], depth: int, required: Sequence[Requirement] = ()) -> Plan:
        random = self.random
        element = next((one for one, many in MANY.items() if many == output), None)
        ways = ["given"] * (output in given) + ["expert"]
        if depth > 0:
            ways += ["expert", "package", "slots"] + ["map"] * 4 * (element is not None)
            ways += ["upcast"] * 4 * (output == WIDE) + ["requirement"] * 3 * (output == WIDE and bool(required))
        way = random.choice(ways)

        def inner(type_id: TypeId) -> Plan:
            return self.plan(type_id, given, depth - 1, required)

        if way == "given":
            return Given(output)
        if way == "upcast":
            return Apply(UPCAST, (inner(FINE),))
        if way == "requirement":
            return Apply(random.choice(required), (inner(WIDE),))
        if way == "map":
            assert element is not None
            taken = random.choice([WIDE, FINE])
            return Map(taken, self.plan(element, (taken,), depth - 1, required), inner(MANY[taken]))
        inputs = tuple(random.choice([WIDE, WIDE, MANY[WIDE], FINE]) for _ in range(random.randrange(depth > 0, 3) if depth else 0))
        name, slots = self.name(len(inputs)), random.choice([0, 1, 1, 2]) if way != "expert" else 0
        if way == "package":
            module: Module = Package(self.world, name, inputs, output, slots,
                                     lambda own: self.plan(output, inputs, depth - 1, own))
        else:
            module = Expert(self.world, name, inputs, output, slots, random.random() < 0.5)
        return Apply(module, tuple(map(inner, inputs)),
                     tuple(self.plan(WIDE, (WIDE,), depth - 1, required) for _ in range(slots)))


def tail(count: int, trials: int, chance: float) -> float:
    """The chance of at least so many failures."""
    return sum(comb(trials, k) * chance**k * (1 - chance) ** (trials - k) for k in range(count, trials + 1))


@pytest.mark.parametrize("seed", range(300))
def test_no_route_fails_more_often_than_its_bound(seed: int) -> None:
    """An empty sequence does not show what its elements would have been made as, so none is run."""
    random = Random(seed)
    world = World(length=random.choice([1, 2, 3]))
    plan = Routes(random, world).plan(random.choice([WIDE, MANY[WIDE]]), (WIDE, FINE, *MANY.values()), 4)
    bound = route_risk(plan, world.rate, world.length, shift=world.shift)
    failing = failures(world, plan)
    if bound is None:
        return
    assert sum(failing) <= bound + 1e-9
    relevant = route_risk(plan, world.rate, world.length, shift=world.shift, relevant=True)
    assert relevant is not None and relevant <= bound + 1e-9
    wrong = sum(any(random.random() < chance for chance in failing) for _ in range(200))
    assert tail(wrong, 200, min(1.0, bound)) > 1e-9


@pytest.fixture
def world() -> World:
    world = World(length=3, rates={"make": 0.01, "read": 0.02, "sum": 0.0, "ask": 0.0}, factors={("read", (FINE,)): 4.0})
    return world


def fine(world: World) -> Plan:
    return Apply(Expert(world, "make", (), FINE), ())


def through_a_requirement(world: World, value: Plan) -> Plan:
    """A package that refines its input and hands it to what it requires, which reads it."""
    package = Package(world, "ask", (FINE,), WIDE, 1,
                      lambda own: Apply(own[0], (Apply(UPCAST, (Given(FINE),)),)))
    return Apply(package, (value,), (Apply(Expert(world, "read", (WIDE,), WIDE), (Given(WIDE),)),))


def through_a_sequence(world: World, elements: Plan) -> Plan:
    refined = Map(FINE, Apply(UPCAST, (Given(FINE),)), elements)
    return Map(WIDE, Apply(Expert(world, "read", (WIDE,), WIDE), (Given(WIDE),)), refined)


def through_both(world: World) -> Plan:
    """A package that has its requirement read every element of a refined sequence."""
    package = Package(world, "ask", (MANY[FINE],), MANY[WIDE], 1,
                      lambda own: Map(WIDE, Apply(own[0], (Given(WIDE),)),
                                      Map(FINE, Apply(UPCAST, (Given(FINE),)), Given(MANY[FINE]))))
    filling = Apply(Expert(world, "read", (WIDE,), WIDE), (Given(WIDE),))
    return Apply(package, (Apply(Expert(world, "sum", (), MANY[FINE]), ()),), (filling,))


def out_of_a_package(world: World) -> Plan:
    package = Package(world, "ask", (FINE,), WIDE, 0, lambda _: Apply(UPCAST, (Given(FINE),)))
    return Apply(Expert(world, "read", (WIDE,), WIDE), (Apply(package, (fine(world),)),))


@pytest.mark.parametrize(("route", "vouched", "plain"), [
    (lambda world: through_a_requirement(world, fine(world)), 0.01 + 4 * 0.02, 0.01 + 0.02),
    (lambda world: through_a_sequence(world, Apply(Expert(world, "sum", (), MANY[FINE]), ())), 3 * 4 * 0.02, 3 * 0.02),
    (through_both, 3 * 4 * 0.02, 3 * 0.02),
    (out_of_a_package, 0.01 + 4 * 0.02, 0.01 + 0.02)])
def test_a_refined_value_needs_a_certificate_by_every_way(world: World, route: Callable[[World], Plan],
                                                          vouched: float, plain: float) -> None:
    plan = route(world)
    assert route_risk(plan, world.rate, 3) == pytest.approx(plain)
    assert route_risk(plan, world.rate, 3, shift=world.shift) == pytest.approx(vouched)
    assert sum(failures(world, plan)) == pytest.approx(vouched)
    assert route_risk(plan, world.rate, 3, shift=lambda module, types: None) is None
    asked: list[tuple[str, tuple[TypeId, ...]]] = []
    route_risk(plan, world.rate, 3, shift=lambda module, types: asked.append((module.manifest.module_id, types)))
    assert asked == [("read", (FINE,))]


def test_what_an_expert_does_with_refined_values_is_not_known(world: World) -> None:
    """It may hand one on to its slot, and it receives what the slot gives."""
    world.rates["use"], world.factors["use", (FINE,)] = 0.0, 1.0
    read = Apply(Expert(world, "read", (WIDE,), WIDE), (Given(WIDE),))
    use = Expert(world, "use", (WIDE,), WIDE, 1, hands_on=True)
    assert route_risk(Apply(use, (Given(WIDE),), (read,)), world.rate, shift=world.shift) == pytest.approx(0.04)
    assert route_risk(Apply(use, (Apply(UPCAST, (fine(world),)),), (read,)), world.rate, shift=world.shift) is None
    refining = Apply(UPCAST, (Apply(Expert(world, "make", (), FINE), ()),))
    assert route_risk(Apply(use, (Given(WIDE),), (refining,)), world.rate, shift=world.shift) is None


@pytest.mark.parametrize("relevant", [False, True])
def test_what_a_certificate_raises_is_passed_on(world: World, relevant: bool) -> None:
    def shift(module: Module, types: tuple[TypeId, ...]) -> float | None:
        raise LookupError(module.manifest.module_id)

    for route in (through_a_requirement(world, fine(world)), through_both(world), out_of_a_package(world)):
        with pytest.raises(LookupError, match="read"):
            route_risk(route, world.rate, 3, shift=shift, relevant=relevant)


def test_an_unknown_form_of_route_has_no_bound(world: World) -> None:
    class Other:
        """A form of route that nobody has written yet."""

    read = Expert(world, "read", (WIDE,), WIDE)
    strange: Any = Other()
    for shift in (None, world.shift):
        assert route_risk(Apply(read, (strange,)), world.rate, shift=shift) is None
        assert route_risk(strange, world.rate, shift=shift) is None
