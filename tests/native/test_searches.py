"""The native search by suggestions against its Python reference, with everything it asks its caller compared."""

import random
from array import array
from collections.abc import Callable, Iterator
from typing import Any

import pytest

from nca import native
from nca.abi import Contract, Manifest
from nca.learning import witness
from nca.learning.references import questions as question_reference
from nca.learning.references import witness as reference
from nca.learning.witness import (VALUE_KINDS, Decomposition, Example, Need, Progress, QuerySession, Request,
                                  SearchStats, Specification, propose)
from nca.planner import Apply, Given, Plan, uses

pytestmark = pytest.mark.skipif(native.load("searches") is None, reason="needs the native searches kernel")
TYPES = ("a", "b", "pair[a,b]", "seq[a]")
OUTPUTS = ("?x", "seq[?x]", "pair[?x,?y]", "a", "b", "seq[a]")


class Expert:
    """A number made of the inputs, of what the slots give and of the expert's own."""

    def __init__(self, manifest: Manifest, own: int, log: list[object]) -> None:
        self.manifest, self.own, self.log = manifest, own, log

    def invoke(self, *arguments: Any) -> int:
        slots = self.manifest.contract.slots
        total = self.own
        for slot, (inputs, _) in zip(arguments, slots, strict=False):
            total += slot(*(place + total % 3 for place in range(len(inputs))))
        for value in arguments[len(slots):]:
            total = total * 3 + value
        self.log.append((self.manifest.ref, total))
        if total % 7 == 6:
            raise ValueError("not for these")
        return total % 3


class Case:
    """Random experts, witnesses, limits and callbacks, the same for one seed."""

    def __init__(self, seed: int) -> None:
        self.random = random.Random(seed)
        self.log: list[object] = []
        self.stats = SearchStats()
        self.universe = tuple(self.random.sample(TYPES, self.random.randint(1, 3)))
        self.providers: dict[str, Callable[[Request], Any]] = {}
        self.modules = [self.expert(number) for number in range(self.random.randint(1, 6))]
        inputs = tuple(self.random.choices(self.universe, k=self.random.randint(0, 3)))
        self.target = self.goal(self.random, inputs, self.random.choice(self.universe), None)

    def note(self, *what: object) -> None:
        self.log.append((*what, self.stats.expansions, self.stats.evaluations, self.stats.path))

    def goal(self, source: random.Random, inputs: tuple[str, ...], output: str, like: Specification | None) -> Specification:
        rows = ([example.inputs for example in like.examples] if like else
                [tuple(source.randrange(3) for _ in inputs) for _ in range(source.randint(0, 3))])
        # Goals whose examples hold such a value are solved anew each time.
        examples = tuple(Example(row, float("nan") if source.random() < .02 else source.randrange(3)) for row in rows)
        return Specification(Contract(inputs, output), examples,
                             frozenset(place for place in range(len(inputs)) if source.random() < .1))

    def expert(self, number: int) -> Expert:
        source = self.random
        inputs = tuple(source.choice((*self.universe * 2, "?x", "seq[?x]", "?z")) for _ in range(source.choice((0, 1, 1, 2, 3))))
        slots = tuple((tuple(source.choice((*self.universe, "?x")) for _ in range(source.randint(0, 2))),
                       source.choice((*self.universe, "?x"))) for _ in range(source.choice((0, 0, 0, 1, 2))))
        name = f"sample.{number}" if source.random() < .5 else None
        manifest = Manifest(f"sample.expert{number}", "1", Contract(inputs, source.choice((*OUTPUTS, *self.universe * 2)), slots),
                            effects=frozenset(), witness=name, witness_queries=name is not None and source.random() < .5)
        if name:
            self.providers[name] = self.provider(number, source.random())
        return Expert(manifest, source.randrange(9), self.log)

    def provider(self, number: int, seed: float) -> Callable[[Request], Iterator[Any]]:
        def suggestions(request: Request) -> Iterator[Any]:
            target, expert = request.target, request.expert
            source = random.Random(f"{seed}{target.contract}{request.arguments is None}")
            self.note("witness", number, target.contract, expert, request.arguments)
            for _ in range(source.randint(0, 5)):
                kind = source.random()
                if kind < .2:
                    yield Progress()
                elif kind < .5:
                    rows = tuple(tuple(source.randrange(3) for _ in target.contract.inputs) for _ in range(source.randint(1, 3)))
                    self.note("answers", (yield Need(rows)))
                else:
                    # Now and then a goal within itself.
                    yield Decomposition(
                        tuple(target if source.random() < .1 and output == target.contract.output else
                              self.goal(source, target.contract.inputs, output, target) for output in expert.inputs),
                        tuple(Specification(Contract(inputs, output), self.goal(source, inputs, output, None).examples)
                              for inputs, output in expert.slots))
        return suggestions

    def fallback(self, seed: float) -> Callable[[Specification, int], Plan | None]:
        def route(goal: Specification, fuel: int) -> Plan | None:
            self.note("fallback", goal.contract, fuel, goal.required)
            source = random.Random(f"{seed}{goal.contract}{fuel}")
            plans: list[Plan | None] = [Given(typ, place) for place, typ in enumerate(goal.contract.inputs)]
            plans += [Apply(module, ()) for module in self.modules
                      if not module.manifest.contract.inputs and not module.manifest.contract.slots]
            return source.choice([*plans, None, None, Given("unknown")])
        return route

    def hints(self, seed: float) -> Callable[..., Iterator[tuple[tuple[int, ...], ...]]]:
        def rows(module: Expert, expert: Contract, goal: Specification) -> Iterator[tuple[tuple[int, ...], ...]]:
            source = random.Random(f"{seed}{expert}{goal.contract}")
            for _ in range(source.randint(0, 3)):
                self.note("hint", module.manifest.ref, expert)
                yield tuple(tuple(source.randrange(3) for _ in expert.inputs) for _ in goal.examples)
        return rows

    def oracle(self, inputs: tuple[int, ...]) -> int:
        self.note("oracle", inputs)
        return sum(inputs) % 3

    def charge(self, units: int, failing: bool) -> Callable[[], bool]:
        def allowed() -> bool:
            nonlocal units
            units -= 1
            self.note("charge", units)
            if failing and units % 13 == 5:
                raise ValueError("the caller's account is closed")
            return units >= 0
        return allowed

    def run(self, monkeypatch: pytest.MonkeyPatch) -> list[object]:
        source = self.random
        monkeypatch.setattr(witness.loaders, "resolve", self.providers.__getitem__)
        options: dict[str, Any] = {"depth": source.randint(1, 5), "expansions": source.choice((1, 3, 20, 200)),
                                   "execution_budget": source.choice((1, 50)), "fallback": self.fallback(source.random())}
        if source.random() < .5:
            options["hints"] = self.hints(source.random())
        if source.random() < .4:
            options["charge"] = self.charge(source.choice((5, 40, 400)), source.random() < .2)
        if source.random() < .3:
            options["agree"] = lambda found, wanted: found % 2 == wanted % 2
        queries = QuerySession(self.oracle, source.choice((0, 1, 3, 30))) if source.random() < .6 else None
        try:
            found: object = propose(self.modules, self.target, types=self.universe, stats=self.stats, queries=queries, **options)
        except ValueError as error:
            found = str(error)
        return [_shape(found), repr(self.stats), queries and (queries.labels, queries.reserved, queries.answered), self.log]


def _shape(plan: object) -> object:
    if isinstance(plan, Apply):
        return (plan.module.manifest.ref, plan.binding, [_shape(part) for part in (*plan.args, *plan.slots)])
    return plan


def _both(monkeypatch: pytest.MonkeyPatch, run: Callable[[], Any]) -> tuple[Any, Any]:
    natively = run()
    with monkeypatch.context() as patched:
        patched.setattr(native, "load", lambda name: None)
        return natively, run()


def test_a_search_asks_and_finds_what_the_reference_does(monkeypatch: pytest.MonkeyPatch) -> None:
    found = 0
    for seed in range(800):
        natively, referred = _both(monkeypatch, lambda seed=seed: Case(seed).run(monkeypatch))
        assert repr(natively) == repr(referred), seed
        found += isinstance(natively[0], (tuple, Given))
    assert found > 100


def _deep(depth: int, **options: Any) -> Plan | None:
    """The route that adds one ``depth`` times to nothing, found by a witness that takes one off."""
    log: list[object] = []

    class Successor(Expert):
        def invoke(self, *arguments: Any) -> int:
            return arguments[0] + 1

    class Nothing(Expert):
        def invoke(self, *arguments: Any) -> int:
            return 0

    target = Specification(Contract(("source",), "number"), (Example((None,), depth),))
    modules = (Successor(Manifest("sample.next", "1", Contract(("number",), "number"), effects=frozenset(), witness="sample.less"), 0, log),
               Nothing(Manifest("sample.nothing", "1", Contract((), "number"), effects=frozenset()), 0, log))
    return propose(modules, target, types=("source", "number"), depth=10**30, expansions=10**30, execution_budget=10**6,
                   fallback=lambda goal, fuel: None, **options)


def _less(request: Request) -> list[Decomposition]:
    less = tuple(Example(example.inputs, example.output - 1) for example in request.target.examples)
    return [Decomposition((Specification(request.target.contract, less),), ())]


def test_goals_nest_as_deep_as_the_limit_and_no_deeper(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(witness.loaders, "resolve", lambda name: _less)
    stats = SearchStats()
    assert _deep(300, stats=stats) is not None
    assert (stats.expansions, stats.evaluations, stats.path) == (1802, 601, ())
    monkeypatch.setattr(witness, "MOST_NESTED", 100)
    stats = SearchStats()
    with pytest.raises(RecursionError, match="more than 100 deep"):
        _deep(300, stats=stats)
    assert stats.path == () and stats.expansions == 601


def test_a_callback_sees_the_work_so_far_and_can_end_the_search(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(witness.loaders, "resolve", lambda name: _less)
    stats = SearchStats()
    seen = []

    def charge() -> bool:
        seen.append((stats.expansions, stats.evaluations, len(stats.path)))
        if len(seen) == 500:
            raise KeyboardInterrupt
        return True

    with pytest.raises(KeyboardInterrupt):
        _deep(10**6, stats=stats, charge=charge)
    assert [spent + tried for spent, tried, _ in seen] == list(range(500))
    assert seen[-1][2] == max(level for _, _, level in seen) > 50 and stats.path == ()


def _value(source: random.Random, depth: int) -> Any:
    kind = source.randrange(12 if depth else 9)
    if kind >= 9:
        items = [_value(source, depth - 1) for _ in range(source.randint(0, 3))]
        return tuple(items) if kind == 9 else items if kind == 10 else {source.choice("abé"): item for item in items}
    return (None, bool(source.randrange(2)), source.randrange(3), source.choice((0., -0., 1., float("inf"), .1)),
            source.choice(("", "a", "1", "é", "\ud800")), source.choice((b"", b"a", b"1")), source.choice((2**64, -2**64, 2**64 + 1)),
            source.choice((1j, {1: 2}, {1}, float("nan"))) if source.random() < .2 else 1, "abcdefghijk")[kind]


def test_equal_values_and_no_others_get_one_number() -> None:
    kernel, source = native.load("searches"), random.Random(5)
    table, referred = kernel.value_table(), question_reference.value_table()
    for _ in range(20_000):
        value = _value(source, 3)
        assert kernel.value_number(table, value, VALUE_KINDS) == question_reference.value_number(referred, value, VALUE_KINDS), value
    deep: Any = 0
    for _ in range(100_000):
        deep = [deep]
    assert kernel.value_number(table, deep, VALUE_KINDS) == -1
    while deep:
        deep = deep[0]


def test_an_account_charges_and_refuses_as_the_reference_does() -> None:
    kernel, source = native.load("searches"), random.Random(6)
    for _ in range(500):
        limit = source.randint(0, 8)
        accounts = (kernel.question_account(limit), question_reference.question_account(limit))
        for _ in range(5):
            questions = array("q", [source.randint(-1, 6) for _ in range(source.randint(1, 5))])
            stop, seen = source.randint(0, 6), []
            for engine, account in zip((kernel, question_reference), accounts, strict=True):
                seen.append([bool(engine.questions_fit(account, questions))])
                if not seen[-1][0]:
                    continue
                batch = engine.begin_questions(account, questions)
                for answer in range(stop):
                    place = engine.next_question(account, batch)
                    seen[-1] += [place, engine.question_labels(account), engine.questions_reserved(account)]
                    if place < 0:
                        break
                    engine.keep_answer(account, batch, answer)
                seen[-1].append(list(engine.question_answers(batch)))
                engine.release_questions(account, batch)
                seen[-1] += [engine.question_labels(account), engine.questions_reserved(account)]
            assert seen[0] == seen[1]


def test_a_route_uses_what_it_must() -> None:
    """The caller is told what a goal requires, and a route without it is not kept."""
    target = Specification(Contract(("a", "a"), "a"), (Example((1, 1), 1),), frozenset({1}))
    route = propose((Expert(Manifest("sample.first", "1", Contract(("b",), "b"), effects=frozenset()), 0, []),), target,
                    types=("a", "b"), depth=1, expansions=9, execution_budget=9, fallback=lambda goal, fuel: None)
    assert route == Given("a", 1) and uses(route, target.contract.inputs) == {1}
    assert reference.propose is not propose
