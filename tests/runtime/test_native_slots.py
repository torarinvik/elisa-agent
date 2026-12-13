"""Slotted routes run in Elisa as a reference evaluation of their plans does (THEORY §20.27)."""

import os
import random
from array import array
from itertools import accumulate
from pathlib import Path

import pytest

from nca import native
from nca.abi import Contract, Manifest
from nca.episodes import Packed, PortExpert
from nca.planner import Apply, Given, Map, Plan
from nca.runtime.slots import SlotRoute

SOURCES = Path(__file__).parents[1] / "native"
pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


class Declaration:
    """A planning module that only declares a contract."""

    def __init__(self, name: str, contract: Contract) -> None:
        self.manifest = Manifest(f"test.{name}", "1", contract)


FLIP = Declaration("flip", Contract(("x",), "x"))
CHOOSE = Declaration("choose", Contract(("x",), "x", ((("x",), "x"), (("x",), "x"))))
COSTS = {FLIP.manifest.ref: 1, CHOOSE.manifest.ref: 2}


@pytest.fixture(scope="module")
def implementations(tmp_path_factory: pytest.TempPathFactory) -> dict[str, PortExpert]:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build the slot experts")
    directory = tmp_path_factory.mktemp("slots")
    for name in ("ports", "slots"):
        native.build_expert(Path(compiler), SOURCES / f"{name}.elisa", Path(runtime), directory / f"{name}.so")
    return {FLIP.manifest.ref: PortExpert(directory / "ports.so", COSTS[FLIP.manifest.ref], 2),
            CHOOSE.manifest.ref: PortExpert(directory / "slots.so", COSTS[CHOOSE.manifest.ref], 3)}


class Exhausted(Exception):
    """The next application cannot be paid."""


class Reference:
    """Evaluates a plan as §20.27 describes: an application is charged before it runs."""

    def __init__(self, budget: int) -> None:
        self.budget, self.spent, self.attempts, self.choice = budget, 0, 0, ""

    def body(self, plan: Plan, value: bytes, top: bool = False) -> bytes:
        if isinstance(plan, Given):
            return value
        assert isinstance(plan, Apply)
        argument = self.body(plan.args[0], value, top)
        cost = COSTS[plan.module.manifest.ref]
        if cost > self.budget - self.spent:
            raise Exhausted
        self.spent += cost
        self.attempts += 1
        if top:
            self.choice = plan.module.manifest.ref
        if plan.module is FLIP:
            return bytes([argument[0] ^ 1])
        if argument[0] % 2 == 0:
            return self.body(plan.slots[0], self.body(plan.slots[0], argument))
        return self.body(plan.slots[1], argument)


stops: list[bool] = []


def random_plan(generator: random.Random, depth: int) -> Plan:
    if depth == 0 or generator.random() < .25:
        return Given("x")
    if generator.random() < .5:
        return Apply(FLIP, (random_plan(generator, depth - 1),))
    return Apply(CHOOSE, (random_plan(generator, depth - 1),),
                 (random_plan(generator, depth - 1), random_plan(generator, depth - 1)))


def packed(values: list[bytes]) -> Packed:
    return Packed(b"".join(values), array("q", accumulate(map(len, values))))


@pytest.mark.parametrize("seed", range(40))
def test_slotted_routes_answer_and_charge_as_the_reference(implementations: dict[str, PortExpert],
                                                           seed: int) -> None:
    generator = random.Random(seed)
    plan = random_plan(generator, 4)
    values = [bytes(generator.randrange(256) for _ in range(generator.randint(1, 3))) for _ in range(24)]
    budget = generator.choice((10**9, generator.randint(0, 60)))
    route = SlotRoute(plan, implementations, ("x",))
    result = route.run(packed(values), steps=len(values), capacity=8, budget=budget, confidence=0.)
    reference, stopped = Reference(budget), False
    for index, value in enumerate(values):
        # A row's choice is its route's last application charged, even in the row that stops the batch.
        reference.choice = ""
        answer = None
        if not stopped:
            try:
                answer = reference.body(plan, value, top=True)
            except Exhausted:
                stopped = True
        assert result.value(index) == answer, (seed, index)
        assert result.choices[index] == (route.references.index(reference.choice) if reference.choice else -1)
    assert (result.spent, result.attempts) == (reference.spent, reference.attempts)
    stops.append(stopped)
    assert result.accepted == sum(result.value(i) is not None for i in range(len(values)))
    assert result.spent <= budget


def test_some_random_batches_stop_for_their_budget() -> None:
    assert len(stops) == 40 and 0 < sum(stops) < 40


def test_nested_fillings_run_in_later_bodies(implementations: dict[str, PortExpert]) -> None:
    inner = Apply(CHOOSE, (Given("x"),), (Apply(FLIP, (Given("x"),)), Given("x")))
    plan = Apply(CHOOSE, (Given("x"),), (inner, Apply(FLIP, (Given("x"),))))
    route = SlotRoute(plan, implementations, ("x",))
    assert route.bodies == 5
    result = route.run(packed([b"\x04", b"\x05"]), steps=2, capacity=4, budget=100, confidence=1.)
    # 4 is even: the outer choice runs `inner` twice, and each inner run flips twice; 5 is odd: one flip.
    assert [result.value(0), result.value(1)] == [b"\x04", b"\x04"]
    assert (result.spent, result.attempts, result.accepted) == (2 + 2 * (2 + 2) + 2 + 1, 1 + 2 * 3 + 2, 2)


def test_routes_are_refused_before_they_run(implementations: dict[str, PortExpert]) -> None:
    plan = Apply(CHOOSE, (Given("x"),), (Given("x"), Given("x")))
    with pytest.raises(LookupError):
        SlotRoute(plan, {}, ("x",))
    with pytest.raises(ValueError):
        SlotRoute(plan, {**implementations, CHOOSE.manifest.ref: PortExpert(Path("slots.so"), 2, 2)}, ("x",))
    with pytest.raises(ValueError):
        SlotRoute(Map("x", Given("x"), Given("seq[x]")), implementations, ("seq[x]",))
    route = SlotRoute(plan, implementations, ("x",))
    route._program[-2] = 0  # a filling that names the route itself
    with pytest.raises(RuntimeError) as refused:
        route.run(packed([b"\x02"]), steps=1, capacity=4, budget=10, confidence=0.)
    assert getattr(refused.value, "code") == 1
