"""Elisa's runner against the one in Python, on random plans of experts that ask, wait, call slots and skip arguments."""

from __future__ import annotations

import random
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from typing import Any

import plan_reference
import pytest

from nca import native, runtime
from nca.abi import NOTHING, Contract, Manifest, Message, Module, Request, SequenceDemand
from nca.abi.types import seq_type
from nca.cache import ResultCache
from nca.planner import Apply, Given, Map, Plan, output_type
from nca.runtime import BudgetExceeded, Filling, InlineExpert, RiskLedger, execute
from nca.workspace import Workspace

pytestmark = pytest.mark.skipif(native.load("execution") is None, reason="needs the execution kernel")
KINDS = ("a", "b")
PURE: frozenset[str] = frozenset()


def number(value: Any) -> int:
    return sum(map(number, value)) + len(value) if isinstance(value, (list, tuple)) else value if isinstance(value, int) else 1


def valued(kind: Any, total: int) -> Any:
    return total % 11 if kind in KINDS else [(total + place) % 11 for place in range(total % 4)]


@dataclass
class Expert:
    """Notes every call it gets, and does what its random settings say."""

    manifest: Manifest
    calls: list[Any]
    mode: str
    asks: tuple[tuple[Any, tuple[tuple[Any, int], ...]], ...]
    own: bool
    again: tuple[int, ...]
    catches: bool
    identity: str | None = None
    table: dict[str, list[Any]] = field(default_factory=dict)

    def __getattr__(self, name: str) -> Any:
        if name in ("demand", "relevant", "risk") and name in self.table:
            return lambda *given: self.told(name, *given)
        raise AttributeError(name)

    def told(self, rule: str, first: Any, *rest: Any) -> Any:
        self.calls.append((rule, self.manifest.module_id, repr(first)))
        return self.table[rule][first if rule != "risk" else 0]

    def invoke(self, *given: Any) -> Any:
        contract = self.manifest.contract
        self.calls.append(("invoke", self.manifest.module_id, repr(given[len(contract.slots):])))
        total = number(given[len(contract.slots):])
        for (inputs, _), times, slot in zip(contract.slots, self.again, given):
            for _ in range(times):
                total += self.called(slot, [total % 7] * len(inputs))
        if self.mode == "question":
            return Request(contract.output, self.asks[0][1], provisional=valued(contract.output, total) if self.own else None)
        return self.waits(total) if self.mode == "waits" else valued(contract.output, total)

    def called(self, slot: Filling, values: list[int]) -> int:
        try:
            return number(slot(*values))
        except BudgetExceeded:
            if not self.catches:
                raise
            return 1

    def waits(self, total: int) -> Iterator[Request]:
        for kind, inputs in self.asks:
            total += number((yield Request(kind, inputs)))
        return valued(self.manifest.contract.output, total)


class World:
    def __init__(self, seed: int) -> None:
        self.random = random.Random(seed)
        self.calls: list[Any] = []
        self.experts: list[Module] = [self.expert(place) for place in range(self.random.randint(3, 6))]
        self.answers = {kind: [plan for _ in range(3) if (plan := self.plan(kind, ("a",), 2)) is not None] for kind in KINDS}

    def expert(self, place: int) -> Expert:
        choose = self.random.choice
        kinds = [*KINDS, seq_type("a")]
        inputs = tuple(choose(kinds) for _ in range(self.random.randint(1, 3)))
        slots = ((("a",), "b"),) if self.random.random() < .3 else ()
        half = [None, NOTHING, frozenset({"f"}), SequenceDemand(lambda element, _: NOTHING if element % 2 else None)]
        table = {"demand": [choose(half) for _ in inputs], "relevant": [choose([True, False]) for _ in inputs],
                 "risk": [choose([.125, None])]}
        return Expert(Manifest(f"m{place}", "1", Contract(inputs, choose(kinds), slots), cost=choose([.5, 1., 2.]), effects=PURE),
                      self.calls, choose(["value", "value", "question", "waits"]),
                      tuple((choose(KINDS), (("a", self.random.randrange(9)),)) for _ in range(2)), choose([True, False]),
                      (choose([0, 1, 2]),), choose([True, False]), choose([None, f"id{place}"]),
                      {rule: row for rule, row in table.items() if self.random.random() < .4})

    def plan(self, kind: Any, inputs: tuple[Any, ...], depth: int) -> Plan | None:
        found: list[Any] = [Given(kind, place) for place, given in enumerate(inputs) if given == kind]
        if depth:
            found += [expert for expert in self.experts if expert.manifest.contract.output == kind] if hasattr(self, "experts") else []
            found += ["map"] if kind not in KINDS else []
        self.random.shuffle(found)
        for option in found:
            if isinstance(option, Given):
                return option
            if option == "map":
                source, body = self.plan(kind, inputs, depth - 1), self.plan("a", ("a",), depth - 1)
                if source is not None and body is not None:
                    return Map("a", body, source)
                continue
            contract = option.manifest.contract
            children = [self.plan(taken, inputs, depth - 1) for taken in contract.inputs]
            children += [self.plan(output, taken, depth - 1) for taken, output in contract.slots]
            if None not in children:
                many = len(contract.inputs)
                return Apply(option, tuple(children[:many]), tuple(children[many:]))
        return None

    def resolve(self, request: Request, chain: tuple[str, ...]) -> Plan | None:
        self.calls.append(("resolve", request.type_id, request.inputs, chain))
        found = self.answers.get(request.type_id, [])
        return found[len(chain) % len(found)] if found and len(chain) < 4 else None


def ran(seed: int, runner: Callable[..., Message], monkeypatch: pytest.MonkeyPatch) -> Any:
    """All that can be seen of two runs of a world's plan in one workspace."""
    monkeypatch.setattr(runtime, "run_plan", runner)
    world = World(seed)
    plan = next((plan for kind in (*KINDS, seq_type("a")) if isinstance(plan := world.plan(kind, ("a", "b", seq_type("a")), 4), (Apply, Map))), None)
    if plan is None:
        return None
    choose = world.random.choice
    given = [Message("a", 3, "input"), Message("b", 8, "input"), Message(seq_type("a"), [4, 1, 6], "input")]
    budget, funds, cache = choose([2, 9, 300]), choose([None, None, 4.5]), choose([None, ResultCache()])
    ledger, workspace, seen = RiskLedger(), Workspace(), []
    for _ in range(2):
        try:
            answer = execute(plan, given, workspace, budget, world, funds, cache, ledger)
            seen.append((answer.type_id, answer.payload, answer.producer))
        except (BudgetExceeded, runtime.UnresolvedRequest) as error:
            seen.append((type(error).__name__, str(error)))
    places = {message.message_id: place for place, message in enumerate(workspace.messages())}
    messages = [(message.type_id, repr(message.payload), message.producer, [places[parent] for parent in message.parents])
                for message in workspace.messages()]
    return seen, messages, workspace.spent, ledger.charge, ledger.uncertified, world.calls


def test_both_runners_ask_the_same_and_answer_the_same(monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.runtime import executing

    kinds: set[str] = set()
    for seed in range(400):
        steered = ran(seed, executing.run_plan, monkeypatch)
        assert steered == ran(seed, plan_reference.run_plan, monkeypatch), seed
        if steered is not None:
            kinds.update(call[0] for call in steered[-1])
            kinds.update(outcome[0] for outcome in steered[0] if len(outcome) == 2)
    assert kinds >= {"invoke", "resolve", "demand", "relevant", "risk", "BudgetExceeded", "UnresolvedRequest"}


def asker(manifest: Manifest, request: Request) -> Module:
    return type("Asker", (), {"manifest": manifest, "invoke": lambda _, *given: request})()


def applied(name: str, inputs: tuple[Any, ...], output: Any, answer: Callable[..., Any], *slots: Any, cost: float = 1.,
            **more: Any) -> Module:
    manifest = Manifest(name, "1", Contract(inputs, output, slots), cost=cost, effects=PURE)
    return type("Applied", (), {"manifest": manifest, "invoke": staticmethod(answer), **more})()


def test_a_map_runs_over_the_answer_to_a_question() -> None:
    many = seq_type("a")
    source = asker(Manifest("asks", "1", Contract(("a",), many), effects=PURE), Request(many, (("a", 2),)))
    plan = Map("a", Apply(applied("next", ("a",), "a", lambda value: value + 1), (Given("a", 0),)), Apply(source, (Given("a", 0),)))
    known = Apply(applied("count", ("a",), many, lambda value: list(range(value))), (Given("a", 0),))
    resolver = type("Resolver", (), {"resolve": lambda *_: known})()
    assert execute(plan, [Message("a", 0, "input")], Workspace(), 9, resolver).payload == [1, 2]


def test_a_result_is_kept_for_the_expert_that_gave_it() -> None:
    """An expert that goes on after a slot ran out of budget is not taken for the one that the budget refused."""
    def careful(slot: Filling, value: int) -> int:
        with pytest.raises(BudgetExceeded):
            slot(value)
        return 7

    dear = applied("dear", ("a",), "a", lambda value: value, cost=5., identity="dear")
    outer = applied("careful", ("a",), "a", careful, (("a",), "a"))
    after = applied("after", ("a",), "a", lambda value: value + 1)
    plan = Apply(after, (Apply(outer, (Given("a", 0),), (Apply(dear, (Given("a", 0),)),)),))
    cache = ResultCache()
    given = [Message("a", 1, "input")]
    assert execute(plan, given, Workspace(), 9, cost_budget=3., cache=cache).payload == 8
    assert execute(Apply(dear, (Given("a", 0),)), given, Workspace(), 1, cache=cache).payload == 1


def test_a_plan_is_read_again_when_an_expert_declares_something_else() -> None:
    expert: Any = applied("grows", ("a",), "a", lambda value: value)
    plan = Apply(expert, (Given("a", 0),))
    given = [Message("a", 1, "input")]
    workspace = Workspace()
    execute(plan, given, workspace, 1)
    type(expert).manifest = Manifest("grows", "2", Contract(("a",), "a"), cost=5., effects=PURE)
    assert execute(plan, given, workspace, 1).producer == "grows@2" and workspace.spent == 6.


def test_an_expert_that_is_a_plan_runs_in_place() -> None:
    double = applied("double", ("a",), "a", lambda value: 2 * value)
    inside = InlineExpert(Manifest("four", "1", Contract(("a",), "a"), effects=PURE), Apply(double, (Apply(double, (Given("a", 0),)),)))
    plan = Apply(inside, (Apply(inside, (Given("a", 0),)),))
    assert output_type(plan) == "a"
    assert execute(plan, [Message("a", 1, "input")], Workspace(), 4).payload == 16
    with pytest.raises(BudgetExceeded):
        execute(plan, [Message("a", 1, "input")], Workspace(), 3)
