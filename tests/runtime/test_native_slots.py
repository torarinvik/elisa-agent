"""Slotted routes run in Elisa as a reference evaluation of their plans does (THEORY §20.27)."""

import os
import random
from array import array
from collections.abc import Sequence
from itertools import accumulate
from pathlib import Path

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest
from nca.episodes import Packed, PortExpert, Workspace
from nca.planner import Apply, Given, Map, Plan
from nca.planner.scoped_batch import ScopedPlans, scoped_shallow
from nca.runtime.slots import SlotPrograms, SlotRoute, SlotWorkspace

SOURCES = Path(__file__).parents[1] / "native"
pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


class Declaration:
    """A planning module that only declares a contract."""

    def __init__(self, name: str, contract: Contract) -> None:
        self.manifest = Manifest(f"test.{name}", "1", contract, calls=tuple(Calls(2., 1.) for _ in contract.slots))

    def invoke(self, *inputs: object) -> object:
        raise AssertionError("slotted execution must use the native expert")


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


def test_decoded_slot_compilation_uses_an_explicit_stack(implementations: dict[str, PortExpert]) -> None:
    plan: Plan = Given("x")
    depth = 2000
    for _ in range(depth):
        plan = Apply(CHOOSE, (Given("x"),), (plan, Given("x")))
    route = SlotRoute(plan, implementations, ("x",))
    assert route.bodies == 1 + 2 * depth
    # An odd observation selects the outermost second filling, leaving the deep branch dormant.
    result = route.run(packed([b"\x05"]), steps=1, capacity=4, budget=2, confidence=1.)
    assert (result.value(0), result.attempts, result.spent) == (b"\x05", 1, 2)


def test_native_slot_compilation_preserves_argument_order_and_repeated_inputs() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    # Given 0, given 1, then a call taking nodes 1, 0, 1.
    plan = [-1, 0, 1, 0, -1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2]
    program = array("q", [0]) * 11
    ends, statuses = array("q", [0]), array("q", [0])
    assert kernel.scoped_slotted([0], [], [], [], [], [0], [7], [0, 0], [2], plan, [len(plan)], [0],
                                 0, program, ends, statuses) == 1
    assert statuses[0] == 0 and ends[0] == len(program)
    assert list(program[7:]) == [-2, -1, -2, 7]


def test_native_slot_compilation_handles_deep_arguments_and_rejects_back_edges() -> None:
    kernel = native.load("planning")
    assert kernel is not None
    depth = 50_000
    # One given followed by a chain of unary applications in dependency order.
    plan = array("q", [-1, 0, 1, 0])
    for child in range(depth):
        plan.extend((0, 0, 1, child, 0))
    plan.append(depth)
    program = array("q", [0]) * (depth + 8)
    ends, statuses = array("q", [0]), array("q", [0])

    def compile_plan() -> None:
        assert kernel.scoped_slotted([0], [], [], [], [], [0], [7], [0], [1], plan, [len(plan)], [0],
                                     0, program, ends, statuses) == 1

    compile_plan()
    assert statuses[0] == 0 and ends[0] == len(program)
    assert list(program[:8]) == [1, 0, 0, 0, 1, depth + 1, 1, -1]
    assert program[8:] == array("q", [7]) * depth
    plan[-3] = depth
    compile_plan()
    assert statuses[0] == 1 and ends[0] == 0


@pytest.mark.parametrize(("order", "expected"), [
    ((0, 1), b"ac"),
    ((1, 0), b"ca"),
    ((1, 1), b"cc"),
])
def test_slot_ports_preserve_order_and_repetition(implementations: dict[str, PortExpert],
                                                  order: tuple[int, int], expected: bytes) -> None:
    pair = Declaration("pair", Contract(("x", "x"), "x"))
    calls = {pair.manifest.ref: implementations[FLIP.manifest.ref]}
    route = SlotRoute(Apply(pair, tuple(Given("x", i) for i in order)), calls, ("x", "x"))
    result = route.run(packed([b"ab", b"c", b"de", b"f"]), steps=2, capacity=2, budget=1, confidence=1.)
    assert (result.value(0), result.value(1)) == (expected, None)
    assert list(result.choices) == [0, -1]
    assert (result.spent, result.attempts, result.accepted) == (1, 1, 1)


def test_composed_slot_body_keeps_live_arguments_across_zero_port_calls(
        implementations: dict[str, PortExpert]) -> None:
    pair = Declaration("pair", Contract(("x", "x"), "x"))
    constant = Declaration("constant", Contract((), "x"))
    calls = {module.manifest.ref: implementations[FLIP.manifest.ref] for module in (pair, constant)}
    plan = Apply(pair, (Given("x"), Apply(constant, ())))
    route = SlotRoute(plan, calls, ("x",))
    result = route.run(packed([b"abc"]), steps=1, capacity=2, budget=2, confidence=1.)
    assert result.value(0) == bytes((97, 42))
    assert (result.spent, result.attempts) == (2, 2)


def test_nested_direct_calls_stop_at_the_exact_budget(implementations: dict[str, PortExpert]) -> None:
    plan: Plan = Apply(FLIP, (Given("x"),))
    depth = 64
    for _ in range(depth):
        plan = Apply(CHOOSE, (Given("x"),), (Given("x"), plan))
    route = SlotRoute(plan, implementations, ("x",))
    # Odd bytes keep selecting the nested filling until the final application.
    batch = packed([b"\x05"])
    workspace = Workspace(1, 1)
    stopped = route.run(batch, steps=1, capacity=1, budget=2 * depth, confidence=1., workspace=workspace)
    assert (stopped.value(0), stopped.attempts, stopped.spent) == (None, depth, 2 * depth)
    counters = workspace._counters
    assert counters is not None and stopped.accepted == 0
    completed = route.run(batch, steps=1, capacity=1, budget=2 * depth + 1, confidence=1., workspace=workspace)
    assert workspace._counters is counters and completed.accepted == 1
    assert (completed.value(0), completed.attempts, completed.spent) == (b"\x04", depth + 1, 2 * depth + 1)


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


# A library to plan over: steps between plain types that flip a byte, a generic chooser whose
# slots run from the bound type to `c`, and a step nothing implements.
STEPS = (Declaration("ab", Contract(("a",), "b")), Declaration("bc", Contract(("b",), "c")))
CHOOSER = Declaration("pick", Contract(("?x",), "box[?x]", ((("?x",), "c"), (("?x",), "c"))))
UNIMPLEMENTED = Declaration("cd", Contract(("c",), "d"))
REQUESTS = ((("a",), "box[a]"), (("b",), "box[b]"), (("a",), "c"), (("a",), "a"), (("c",), "a"),
            (("c",), "d"), (("b", "a"), "box[a]"))


def planned(implementations: dict[str, PortExpert],
            requests: Sequence[tuple[tuple[str, ...], str]]) -> tuple[ScopedPlans, dict[str, PortExpert]]:
    """The library's plans for `requests`, and its implementations by the test experts."""
    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("native planner disabled")
    by_ref = {STEPS[0].manifest.ref: implementations[FLIP.manifest.ref],
              STEPS[1].manifest.ref: implementations[FLIP.manifest.ref],
              CHOOSER.manifest.ref: implementations[CHOOSE.manifest.ref]}
    return scoped_shallow(kernel, [CHOOSER, *STEPS, UNIMPLEMENTED], requests, fuel=4, specialization_fuel=4), by_ref


def observed(generator: random.Random, available: Sequence[str], steps: int) -> Packed:
    """`steps` random observations, one nonempty span for each of `available`."""
    columns = [[bytes(generator.randrange(256) for _ in range(generator.randint(1, 3))) for _ in range(steps)]
               for _ in available]
    return packed([value for row in zip(*columns, strict=True) for value in row])


def test_planned_batches_compile_in_elisa_and_run_as_their_decoded_plans(
        implementations: dict[str, PortExpert]) -> None:
    plans, by_ref = planned(implementations, REQUESTS)
    programs = SlotPrograms(plans, by_ref)
    assert programs.references == (CHOOSER.manifest.ref, *(step.manifest.ref for step in STEPS))
    generator = random.Random(7)
    ran = 0
    for index, (available, _) in enumerate(REQUESTS):
        plan = plans[index]
        if plan is None:
            assert programs.program(index) is None
            continue
        if any(isinstance(node, Apply) and node.module is UNIMPLEMENTED for node in _nodes(plan)):
            with pytest.raises(LookupError):
                programs.program(index)
            continue
        observations = observed(generator, available, 12)
        for budget in (10**9, 9):
            route = SlotRoute(plan, by_ref, available)
            expected = route.run(observations, steps=12, capacity=8, budget=budget, confidence=0.)
            result = programs.run(index, observations, steps=12, capacity=8, budget=budget, confidence=0.)
            assert result is not None
            assert [result.value(row) for row in range(12)] == [expected.value(row) for row in range(12)]
            assert (result.spent, result.attempts, result.accepted) == (expected.spent, expected.attempts,
                                                                        expected.accepted)
            assert [programs.references[c] if c >= 0 else None for c in result.choices[:12]] == \
                [route.references[c] if c >= 0 else None for c in expected.choices[:12]]
        ran += 1
    assert ran == 5 and list(programs.statuses).count(6) == 1


def test_request_indices_do_not_wrap_twice(implementations: dict[str, PortExpert]) -> None:
    plans, by_ref = planned(implementations, REQUESTS[:2])
    programs = SlotPrograms(plans, by_ref)
    observation = packed([b"\x05"])
    batch = programs.run_all([observation, observation], steps=1, capacity=8, budget=100, confidence=0.)
    for index in (-2, -1):
        assert plans[index] == plans[index + 2]
        assert programs.program(index) == programs.program(index + 2)
        assert batch[index] == batch[index + 2]
    for index in (-3, -4, 2):
        with pytest.raises(IndexError):
            plans[index]
        with pytest.raises(IndexError):
            programs.program(index)
        with pytest.raises(IndexError):
            programs.run(index, observation, steps=1, capacity=8, budget=100, confidence=0.)
        with pytest.raises(IndexError):
            batch[index]


def test_planned_workspace_reuse_across_plans_and_budgets(implementations: dict[str, PortExpert]) -> None:
    workspace = SlotWorkspace(2, 2, 4)
    observations = [packed([b"\x05", b"\x04"])] * 2
    plans, calls = planned(implementations, REQUESTS[:2])
    first = SlotPrograms(plans, calls).run_all(observations, steps=2, capacity=4, budget=100,
                                               confidence=0., workspace=workspace)
    saved = first[0]
    assert saved is not None and saved.accepted == 2
    plans, calls = planned(implementations, (REQUESTS[2], REQUESTS[4]))
    programs = SlotPrograms(plans, calls)
    second = programs.run_all(observations, steps=2, capacity=4, budget=0, confidence=0., workspace=workspace)
    assert second[1] is None
    stopped = second[0]
    assert stopped is not None and (stopped.spent, stopped.attempts, stopped.accepted) == (0, 0, 0)
    assert list(stopped.choices) == [-1, -1]
    assert stopped.value(0) is None and stopped.value(1) is None
    assert saved.value(0) is not None and saved.value(1) is not None
    for wrong in (SlotWorkspace(1, 4, 4), SlotWorkspace(2, 3, 4), SlotWorkspace(2, 2, 5)):
        with pytest.raises(ValueError, match="workspace"):
            programs.run_all(observations, steps=2, capacity=4, budget=1, confidence=0., workspace=wrong)


def test_a_planned_batch_runs_in_one_call_as_its_programs_do_alone(
        implementations: dict[str, PortExpert]) -> None:
    requests = [request for request in REQUESTS if request[1] != "d"]
    plans, by_ref = planned(implementations, requests)
    programs = SlotPrograms(plans, by_ref)
    generator = random.Random(11)
    observations = [observed(generator, available, 12) for available, _ in requests]
    for budget in (10**9, 9):
        batch = programs.run_all(observations, steps=12, capacity=8, budget=budget, confidence=0.)
        assert len(batch) == len(requests)
        for index in range(len(requests)):
            alone = programs.run(index, observations[index], steps=12, capacity=8, budget=budget, confidence=0.)
            together = batch[index]
            if alone is None:
                assert together is None and plans[index] is None
                continue
            assert together is not None
            assert [together.value(row) for row in range(12)] == [alone.value(row) for row in range(12)]
            assert (together.spent, together.attempts, together.accepted, list(together.choices)) == \
                (alone.spent, alone.attempts, alone.accepted, list(alone.choices))
    with pytest.raises(ValueError):
        programs.run_all(observations[:-1], steps=12, capacity=8, budget=10, confidence=0.)
    with pytest.raises(RuntimeError):
        programs.run_all(observations, steps=13, capacity=8, budget=10, confidence=0.)
    unsupported, _ = planned(implementations, REQUESTS)
    with pytest.raises(LookupError):
        SlotPrograms(unsupported, by_ref).run_all([packed([b"\x01"])] * len(REQUESTS), steps=1, capacity=8,
                                                  budget=10, confidence=0.)


def _nodes(plan: Plan) -> list[Plan]:
    nodes, pending = [], [plan]
    while pending:
        node = pending.pop()
        nodes.append(node)
        if isinstance(node, Apply):
            pending.extend((*node.args, *node.slots))
    return nodes
