"""Capability gaps and kernel-mediated acquisition (§20.9)."""

from collections.abc import Generator
from itertools import combinations, combinations_with_replacement, product
import random
from typing import Any

import pytest

from reference import gaps_reference
from nca.abi import Contract, Manifest, Message, Module, Request
from nca.kernel import Kernel
from nca.planner import Apply, Map, Plan, plan, plan_task
from nca.planner.gaps import Repaired, fewest_missing, gaps, medium, repair
from nca.runtime import execute
from nca.workspace import Workspace


class Step:
    """Adds ``delta`` to its inputs; with ``requests``, it asks the kernel for a
    value of that type from its input and continues with the answer."""

    def __init__(self, inputs: tuple[str, ...], output: str, delta: int = 1,
                 requests: str | None = None) -> None:
        self.delta, self.requests = delta, requests
        name = f"{'+'.join(inputs)}->{output}"
        self.manifest = Manifest(name, "1", Contract(inputs, output), effects=frozenset())

    def invoke(self, *values: Any) -> Any:
        if self.requests is not None:
            return self.ask(values[0])
        return sum(values) + self.delta

    def ask(self, value: int) -> Generator[Request, object, object]:
        answer = yield Request(str(self.requests), (("s", value),))
        return answer


LIBRARY = [Step(("s",), "x"), Step(("x",), "y"), Step(("z",), "g"), Step(("y", "s"), "w"),
           Step(("w",), "v")]
TYPES = ["s", "x", "y", "z", "g", "w", "v", "u"]


def test_gaps_are_exactly_the_single_connector_repairs() -> None:
    """``NCA.gap_iff``, differentially against the planner over every pair."""
    found = {gap.contract for gap in gaps(LIBRARY, ("s",), "g")}
    for source, target in product(TYPES, TYPES):
        if source == target:
            continue
        repaired = plan([*LIBRARY, Step((source,), target)], ("s",), "g") is not None
        assert repaired == (Contract((source,), target) in found), (source, target)
    assert Contract(("w",), "z") in found and Contract(("u",), "g") not in found


def test_no_gaps_when_a_route_exists() -> None:
    assert gaps(LIBRARY, ("s",), "v") == []


def test_repair_avoids_refused_connectors_and_keeps_acquisitions() -> None:
    asked: list[Contract] = []

    def acquire(contract: Contract) -> Module | None:
        asked.append(contract)
        return Step(contract.inputs, contract.output, 10) if contract == Contract(
            ("y",), "z") else None

    repaired = repair(LIBRARY, ("s",), "g", acquire, attempts=100)
    assert repaired is not None and repaired.requests == len(asked) == len(set(asked))
    assert [m.manifest.contract for m in repaired.acquired] == [Contract(("y",), "z")]
    result = execute(repaired.route, (Message("s", 0, "input"),), Workspace(), 10)
    assert result.payload == 13
    assert repair(LIBRARY, ("s",), "g", lambda contract: None, attempts=5) is None


def test_repair_rejects_an_expert_with_another_contract() -> None:
    with pytest.raises(ValueError, match="contract"):
        repair(LIBRARY, ("s",), "g", lambda contract: Step(("s",), "u"), attempts=1)


def test_repair_falls_back_to_longer_routes_around_refusals() -> None:
    """``NCA.repair_sound``: with direct jumps refused, two acquired connectors
    complete the route."""
    library = [Step(("s",), "x"), Step(("y",), "z"), Step(("w",), "g")]
    allowed = {Contract(("x",), "y"), Contract(("z",), "w")}

    def acquire(contract: Contract) -> Module | None:
        return Step(contract.inputs, contract.output, 0) if contract in allowed else None

    assert repair(library, ("s",), "g", acquire, attempts=100) is None
    repaired = repair(library, ("s",), "g", acquire, attempts=100, missing=2)
    assert repaired is not None
    assert {m.manifest.contract for m in repaired.acquired} == allowed
    result = execute(repaired.route, (Message("s", 0, "input"),), Workspace(), 10)
    assert result.payload == 3


def test_fewest_missing_is_minimal_against_brute_force() -> None:
    """``NCA.repair_complete``: no smaller set of allowed connectors reaches the goal."""
    rng = random.Random(7)
    types = [f"t{k}" for k in range(6)]
    pairs = [(a, b) for a, b in product(types, types) if a != b]
    sizes = set()
    for _ in range(60):
        library = [Step((a,), b) for a, b in (rng.sample(types, 2) for _ in range(4))]
        allowed = rng.sample(pairs, 6)
        refused = frozenset(set(pairs) - set(allowed))
        source, goal = rng.sample(types, 2)
        least = None
        for size in range(4):
            if any(plan([*library, *(Step((a,), b) for a, b in added)], (source,), goal)
                   for added in combinations(allowed, size)):
                least = size
                break
        path = fewest_missing(library, (source,), goal, 3, refused)
        assert (None if path is None else len(path)) == least
        assert path is None or set(path) <= set(allowed)
        sizes.add(least)
    assert {2, 3} & sizes


def outline(route: Plan) -> object:
    """``route`` with manifests in place of modules, since each search makes its own stand-ins."""
    if isinstance(route, Apply):
        return route.module.manifest, [*map(outline, route.args)], [*map(outline, route.slots)], route.binding
    if isinstance(route, Map):
        return route.element, outline(route.body), outline(route.source)
    return route


def test_the_native_search_for_what_is_missing_agrees_with_the_reference() -> None:
    """The same contracts in the same order with the same routes, and the same connectors, also around refusals and
    among experts with slots, sequences or variables."""
    rng = random.Random(11)
    types = ["a", "b", "c", "d", "seq[a]", "seq[b]"]
    contracts = [Contract(("?x",), "box[?x]"), Contract(("seq[?x]",), "?x"), Contract(("box[a]",), "c"),
                 Contract(("seq[?x]",), "seq[?y]", ((("?x",), "?y"),)), Contract((), "d")]
    counts = [0, 0]
    for _ in range(80):
        library = [Step(tuple(rng.sample(types, rng.randint(1, 2))), rng.choice(types)) for _ in range(3)]
        for contract in rng.sample(contracts, 2):
            step = Step(("a",), "a")
            step.manifest = Manifest(f"general/{contract}", "1", contract)
            library.insert(rng.randrange(4), step)
        available, goal = tuple(rng.choices(types, k=2)), rng.choice(types)
        required = frozenset({1} if rng.random() < 0.3 else ())
        refused = frozenset((rng.choice(types), rng.choice(types)) for _ in range(6))
        found = gaps(library, available, goal, 4, 2, required=required)
        path = fewest_missing(library, available, goal, 2, refused)
        expected = gaps_reference.gaps(library, available, goal, 4, 2, required)
        assert [(gap.contract, outline(gap.route)) for gap in found] == [
            (gap.contract, outline(gap.route)) for gap in expected]
        assert path == gaps_reference.fewest_missing(library, available, goal, 2, refused)
        counts[0] += len(found)
        counts[1] += bool(path)
    assert min(counts) > 20


def test_the_native_repair_agrees_with_the_reference() -> None:
    """The same experts asked for in the same order, and the same route, with refusals, companions, priorities, inputs that
    must be used, media and few attempts."""
    rng = random.Random(5)
    types = ["a", "b", "c", "d", "e", "seq[a]"]
    outcomes = [0, 0, 0, 0]
    for case in range(300):
        library: list[Module] = [Step(tuple(rng.sample(types, rng.randint(1, 2))), rng.choice(types))
                                 for _ in range(rng.randint(0, 4))]
        available, goal = tuple(rng.choices(types, k=rng.randint(1, 2))), rng.choice(types)
        willing = rng.choice([0.1, 0.4, 0.9])
        required = frozenset({0} if rng.random() < 0.2 else ())
        media = rng.sample(types, 3) if not required and rng.random() < 0.4 else None
        if media is not None and rng.random() < 0.3:
            library += medium(rng.choice(types))[1:]
        options: dict[str, Any] = {
            "attempts": rng.choice([0, 1, 3, 60]) if media is None else 60, "missing": 1 if required else rng.randint(1, 3),
            "fuel": rng.randint(1, 5), "media": media, "arity": rng.randint(1, 2), "required": required,
            "priority": (lambda contract: len(contract.output) - len(contract.inputs)) if rng.random() < 0.3 else None}

        def repaired(search: Any) -> tuple[Repaired | None, list[Contract]]:
            asked: list[Contract] = []

            def acquire(contract: Contract) -> Module | tuple[Module, ...] | None:
                asked.append(contract)
                draw = random.Random(f"{case} {contract}")
                if draw.random() >= willing:
                    return None
                expert = Step(contract.inputs, contract.output)
                return expert if draw.random() < 0.7 else (expert, Step((contract.output,), draw.choice(types)))

            return search(library, available, goal, acquire, **options), asked

        (found, asked), (expected, wanted) = repaired(repair), repaired(gaps_reference.repair)
        assert asked == wanted, (case, options)
        assert (found is None) == (expected is None)
        outcomes[0] += found is None
        if found is not None and expected is not None:
            assert found.requests == expected.requests == len(asked)
            assert outline(found.route) == outline(expected.route)
            assert [m.manifest.contract for m in found.acquired] == [m.manifest.contract for m in expected.acquired]
            outcomes[1] += len(found.acquired) == 1
            outcomes[2] += len(found.acquired) > 1
            outcomes[3] += media is not None and len(found.acquired) > 2
    assert min(outcomes) > 10, outcomes


def test_a_priority_orders_gaps_and_must_be_finite() -> None:
    plain = gaps(LIBRARY, ("s",), "g")
    worth = {gap.contract: float(place % 3) for place, gap in enumerate(plain)}
    ordered = gaps(LIBRARY, ("s",), "g", priority=worth.__getitem__)
    assert [gap.contract for gap in ordered] == sorted(worth, key=lambda contract: -worth[contract])
    with pytest.raises(ValueError, match="finite"):
        gaps(LIBRARY, ("s",), "g", priority=lambda contract: float("nan"))
    with pytest.raises(ValueError, match="finite"):
        repair(LIBRARY, ("s",), "g", lambda contract: None, 5, priority=lambda contract: float("inf"))


def test_a_medium_grows_within_the_attempts() -> None:
    asked: list[Contract] = []

    def acquire(contract: Contract) -> None:
        asked.append(contract)

    assert repair([], ("s",), "g", acquire, attempts=2, media=["x", "y", "z"]) is None
    assert [contract.inputs for contract in asked] == [("x",), ("y",)]


def test_founding_a_medium_changes_no_reachability() -> None:
    """``NCA.founded_keeps`` and ``NCA.founded_medium``, against the planner."""
    rng = random.Random(11)
    types = [f"t{k}" for k in range(6)]
    for _ in range(30):
        library = [Step((a,), b) for a, b in (rng.sample(types, 2) for _ in range(5))]
        founder = rng.choice(types)
        constructor, into, out = medium(founder)
        founded = [*library, into, out]
        for x, y in product(types, types):
            if x != y:
                assert (plan(library, (x,), y) is None) == (plan(founded, (x,), y) is None)
        for x in types:
            reaches = x == founder or plan(library, (x,), founder) is not None
            assert reaches == (plan(founded, (x,), constructor.type()) is not None)
    assert medium("t0")[0].ref == medium("t0")[0].ref != medium("t1")[0].ref


def test_repair_invents_a_medium_when_no_connector_is_allowed() -> None:
    library = [Step(("s",), "x")]
    hub = medium("g")[0].type()

    def acquire(contract: Contract) -> Module | None:
        return Step(contract.inputs, contract.output, 5) if contract.output == hub else None

    assert repair(library, ("s",), "g", acquire, attempts=50, missing=2) is None
    repaired = repair(library, ("s",), "g", acquire, attempts=50, missing=2, media=["x"])
    assert repaired is not None
    assert [m.manifest.contract for m in repaired.acquired[2:]] == [Contract(("x",), hub)]
    assert repaired.requests == 1
    result = execute(repaired.route, (Message("s", 0, "input"),), Workspace(), 10)
    assert result.payload == 6


def test_the_kernel_serves_an_unservable_request_by_acquisition() -> None:
    asker = Step(("s",), "answer", requests="g")
    route = plan([asker], ("s",), "answer")
    assert route is not None
    with pytest.raises(Exception, match="no route"):
        execute(route, (Message("s", 0, "input"),), Workspace(), 10, Kernel(LIBRARY))

    def acquire(contract: Contract) -> Module | None:
        return Step(contract.inputs, contract.output, 100) if contract.output == "z" else None

    kernel = Kernel(LIBRARY, acquire=acquire)
    result = execute(route, (Message("s", 0, "input"),), Workspace(), 10, kernel)
    assert len(kernel.acquired) == 1 and kernel.acquired[0].manifest.contract.output == "z"
    assert result.payload == {"s": 101, "x": 102, "y": 103}[
        kernel.acquired[0].manifest.contract.inputs[0]]
    again = execute(route, (Message("s", 0, "input"),), Workspace(), 10, kernel)
    assert again.payload == result.payload and len(kernel.acquired) == 1


def test_companions_are_installed_with_the_requested_expert() -> None:
    def acquire(contract: Contract) -> tuple[Module, ...] | None:
        source, target = contract.inputs[0], contract.output
        return (Step((source,), target), Step((target,), source)) if source == "x" else None

    repaired = repair([Step(("s",), "x")], ("s",), "g", acquire, attempts=20)
    assert repaired is not None
    assert [m.manifest.contract for m in repaired.acquired] == [
        Contract(("x",), "g"), Contract(("g",), "x")]


def test_gaps_with_several_inputs_are_exactly_the_one_expert_repairs() -> None:
    """``NCA.horn_gap_iff``, against the planner over every binary contract."""
    library = [Step(("s",), "x"), Step(("s",), "y"), Step(("x", "y"), "w"), Step(("z",), "g")]
    found = {(frozenset(g.contract.inputs), g.contract.output)
             for g in gaps(library, ("s",), "g", arity=2)}
    names = ["s", "x", "y", "w", "z", "g", "u"]
    for inputs in [*((a,) for a in names), *combinations(names, 2)]:
        for target in names:
            if target in inputs:
                continue
            repaired = plan([*library, Step(inputs, target)], ("s",), "g") is not None
            assert repaired == ((frozenset(inputs), target) in found), (inputs, target)
    assert (frozenset({"x", "y"}), "z") in found
    assert [len(g.contract.inputs) for g in gaps(library, ("s",), "g", arity=2)] == sorted(
        len(g.contract.inputs) for g in gaps(library, ("s",), "g", arity=2))


def test_repair_acquires_an_expert_combining_two_inputs() -> None:
    library = [Step(("s",), "x", 1), Step(("s",), "y", 2)]

    def acquire(contract: Contract) -> Module | None:
        return Step(contract.inputs, contract.output, 0) if len(contract.inputs) == 2 else None

    assert repair(library, ("s",), "g", acquire, attempts=50) is None
    repaired = repair(library, ("s",), "g", acquire, attempts=50, arity=2)
    assert repaired is not None and len(repaired.acquired[0].manifest.contract.inputs) == 2
    result = execute(repaired.route, (Message("s", 10, "input"),), Workspace(), 10)
    inputs = repaired.acquired[0].manifest.contract.inputs
    assert result.payload == sum({"s": 10, "x": 11, "y": 12}[t] for t in inputs)


def test_repeated_input_contracts_are_enumerated_and_bind_distinct_positions() -> None:
    available = ("a", "a", "b")
    target = Contract(("a", "a", "b"), "g")
    candidates = {gap.contract for gap in gaps([], available, "g", arity=3)}
    assert target in candidates
    for inputs in combinations_with_replacement(("a", "b"), 3):
        assert Contract(inputs, "g") in candidates
    expert = Step(target.inputs, target.output, 0)
    route = plan([expert], available, "g")
    assert route is not None
    result = execute(route, (Message("a", 2, "first"), Message("a", 5, "second"),
                             Message("b", 11, "third")), Workspace(), 20)
    assert result.payload == 18


def test_task_plan_does_not_drop_supplied_roles() -> None:
    inputs = ("a", "a", "b", "c")
    short = Step(("a", "b"), "g", 0)
    full = Step(inputs, "g", 0)
    assert plan_task([short], inputs, "g") is None
    route = plan_task([short, full], inputs, "g")
    assert route is not None
    messages = tuple(Message(t, value, str(i)) for i, (t, value) in
                     enumerate(zip(inputs, (2, 5, 11, 17), strict=True)))
    assert execute(route, messages, Workspace(), 20).payload == 35


def test_repair_respects_required_task_positions() -> None:
    inputs = ("a", "a", "b", "c")
    short = Step(("a", "b"), "g", 0)
    required = frozenset(range(len(inputs)))
    target = Contract(inputs, "g")
    requested: list[Contract] = []

    def acquire(contract: Contract) -> Module | None:
        requested.append(contract)
        return Step(contract.inputs, contract.output, 0) if contract == target else None

    with pytest.raises(ValueError, match="single-gap"):
        repair([short], inputs, "g", acquire, attempts=200, arity=4,
               missing=2, required=required)
    result = repair([short], inputs, "g", acquire, attempts=200, arity=4, required=required)
    assert result is not None and target in requested
    messages = tuple(Message(t, v, str(i)) for i, (t, v) in
                     enumerate(zip(inputs, (2, 5, 11, 17), strict=True)))
    assert execute(result.route, messages, Workspace(), 20).payload == 35
