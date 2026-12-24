"""Compiled routes agree with the runtime (THEORY §34)."""

import random
from typing import Any

import pytest
from reference import compiled_routes as reference

from nca.abi import NOTHING, Contract, Demand, Manifest, Message, Request, SequenceDemand
from nca.cache import ResultCache
from nca.compile import NotCompilable, compile_route
from nca.planner import Apply, Given, Map
from nca.runtime import _LEDGER, RiskLedger, execute
from nca.workspace import Workspace

TEXT, WORD, LENGTH, LENGTHS, TOTAL = "text.v1", "word.v1", "len.v1", "list[len.v1]", "total.v1"


class Expert:
    def __init__(self, name: str, inputs: tuple[str, ...], output: str, function: Any,
                 slots: tuple = ()) -> None:
        self.manifest = Manifest(name, "1.0.0", Contract(inputs, output, slots))
        self.function = function
        self.calls = 0

    def invoke(self, *values: Any) -> Any:
        self.calls += 1
        return self.function(*values)


class Batched(Expert):
    def __init__(self, *args: Any) -> None:
        super().__init__(*args)
        self.batches: list[int] = []

    def invoke_batch(self, column: list[Any]) -> list[Any]:
        self.batches.append(len(column))
        return [self.function(value) for value in column]


class EvenReader(Expert):
    """Sums the lengths at even positions, reading nothing at odd ones."""

    def demand(self, index: int, demand: Demand) -> Demand:
        return SequenceDemand(lambda i, n: None if i % 2 == 0 else NOTHING)


def route(measure: Expert, total: Expert) -> Apply:
    split = Expert("split", (TEXT,), f"list[{WORD}]", str.split)
    mapped = Map(WORD, Apply(measure, (Given(WORD),)), Apply(split, (Given(TEXT),)))
    return Apply(total, (mapped,))


def run(plan: Apply, text: str) -> Any:
    return execute(plan, [Message(TEXT, text, "input")], Workspace(), 100).payload


TEXTS = ["a bc def", "", "gh", "i jk lmn opqr st"]


def test_compiled_route_equals_the_runtime_and_batches_maps() -> None:
    measure = Batched("measure", (WORD,), LENGTH, len)
    plan = route(measure, Expert("total", (LENGTHS,), TOTAL, sum))
    compiled = compile_route(plan, (TEXT,))
    assert compiled([(t,) for t in TEXTS]) == [run(plan, t) for t in TEXTS] == [6, 0, 2, 12]
    assert measure.batches == [9]  # Every row's words in one call.
    assert compiled([]) == []


def test_compiled_route_honors_demand_per_element() -> None:
    measure = Batched("measure", (WORD,), LENGTH, len)
    reader = EvenReader("even", (LENGTHS,), TOTAL,
                        lambda xs: sum(x for i, x in enumerate(xs) if i % 2 == 0))
    plan = route(measure, reader)
    assert compile_route(plan, (TEXT,))([(t,) for t in TEXTS]) == [run(plan, t) for t in TEXTS]
    assert measure.batches == [6]  # Even positions only: 2 + 0 + 1 + 3.


def test_experts_without_batch_forms_are_invoked_per_row() -> None:
    measure = Expert("measure", (WORD,), LENGTH, len)
    plan = route(measure, Expert("total", (LENGTHS,), TOTAL, sum))
    assert compile_route(plan, (TEXT,))([(t,) for t in TEXTS]) == [6, 0, 2, 12]
    assert measure.calls == 9


def test_routes_needing_the_kernel_are_not_compiled() -> None:
    slot = ((WORD,), LENGTH)
    higher = Expert("higher", (TEXT,), TOTAL, lambda f, t: 0, slots=(slot,))
    plan = Apply(higher, (Given(TEXT),), (Apply(Expert("m", (WORD,), LENGTH, len),
                                                (Given(WORD),)),))
    with pytest.raises(NotCompilable, match="slots"):
        compile_route(plan, (TEXT,))
    asking = Expert("ask", (TEXT,), TOTAL, lambda t: Request(TOTAL, ((TEXT, t),)))
    with pytest.raises(NotCompilable, match="kernel"):
        compile_route(Apply(asking, (Given(TEXT),)), (TEXT,))([("x",)])


class Reporting(Batched):
    """Reports a risk that depends on its output, and is pure and identified."""

    def __init__(self, *args: Any) -> None:
        super().__init__(*args)
        self.manifest = Manifest(self.manifest.module_id, "1.0.0", self.manifest.contract,
                                 effects=frozenset())
        self.identity = "measure-ref"

    def risk(self, output: int, *inputs: Any) -> float:
        return 0.01 * output


def ledger_of(plan: Apply, text: str) -> RiskLedger:
    ledger = RiskLedger()
    execute(plan, [Message(TEXT, text, "input")], Workspace(), 100, ledger=ledger)
    return ledger


def test_compiled_ledgers_charge_each_row_as_the_runtime_does() -> None:
    reader = EvenReader("even", (LENGTHS,), TOTAL,
                        lambda xs: sum(x for i, x in enumerate(xs) if i % 2 == 0))
    plan = route(Reporting("measure", (WORD,), LENGTH, len), reader)
    ledgers = [RiskLedger() for _ in TEXTS]
    compile_route(plan, (TEXT,))([(t,) for t in TEXTS], ledgers=ledgers)
    for text, ledger in zip(TEXTS, ledgers):
        expected = ledger_of(plan, text)
        assert ledger.charge == pytest.approx(expected.charge)
        assert ledger.uncertified == expected.uncertified
        assert [(m, v) for m, v, _ in ledger.entries] == [(m, v) for m, v, _ in expected.entries]
    # Only even-position words are charged; split and even report nothing.
    assert ledgers[0].charge == pytest.approx(0.04)
    assert ledgers[0].uncertified == ["split", "even"]
    with pytest.raises(ValueError, match="ledgers"):
        compile_route(plan, (TEXT,))([("a",)], ledgers=[])


def test_compiled_routes_read_and_fill_the_cache_once_per_distinct_input() -> None:
    measure = Reporting("measure", (WORD,), LENGTH, len)
    plan = route(measure, Expert("total", (LENGTHS,), TOTAL, sum))
    compiled, cache = compile_route(plan, (TEXT,)), ResultCache()
    rows = [("a bb a",), ("bb ccc",)]
    assert compiled(rows, cache=cache) == [4, 5]
    assert measure.batches == [3]  # "a", "bb", "ccc": duplicates evaluated once.
    assert compiled(rows, cache=cache) == [4, 5]
    assert measure.batches == [3]  # Every word served by the cache.
    checked = ResultCache(check_rate=1.0)
    compiled(rows, cache=checked)
    compiled(rows, cache=checked)
    assert measure.batches == [3, 3, 3] and checked.checks["measure-ref"].checked == 3


class Drawn(Expert):
    """An expert of a random route: what it declares and offers is drawn. It adds up what it gets, to a multiple or a list."""

    def __init__(self, name: str, inputs: tuple[str, ...], output: str, draw: random.Random, trace: list[Any]) -> None:
        super().__init__(name, inputs, output, None)
        self.manifest = Manifest(name, "1.0.0", self.manifest.contract, effects=frozenset())
        self.factor, self.trace = draw.randrange(1, 5), trace
        if draw.random() < 0.6:
            self.identity = f"{name}-ref"
        if draw.random() < 0.4:
            self.invoke_batch = lambda *columns: [self.invoke(*row) for row in zip(*columns, strict=True)]
        if draw.random() < 0.6:
            self.risk = lambda output, *values: None if self.weight(output) % 5 == 4 else 0.001 * (self.weight(output) % 7)
        if draw.random() < 0.5:
            self.demand = self.declared(draw.randrange(6))
        if draw.random() < 0.3:
            self.decides = self.declared(draw.randrange(6))
        self.accounts_inside = draw.random() < 0.2

    @staticmethod
    def declared(kind: int) -> Any:
        every = SequenceDemand(lambda i, n: None if (i + kind) % 2 == 0 or i == n - 1 else NOTHING)
        named = SequenceDemand(lambda i, n: frozenset({"part"}) if i == 0 else NOTHING)
        kinds = {0: every, 1: named, 2: None, 3: NOTHING}
        return lambda place, wanted: NOTHING if wanted == NOTHING else kinds.get(kind, wanted) if place == 0 else wanted

    def weight(self, value: Any) -> int:
        return 1 if value is None else value if isinstance(value, int) else sum((i + 1) * self.weight(v) for i, v in enumerate(value))

    def invoke(self, *values: Any) -> Any:
        ledger = _LEDGER.get()
        if self.accounts_inside and ledger is not None:
            ledger.charge += 0.5
        self.trace.append((self.manifest.module_id, repr(values), self.accounts_inside and ledger is not None and id(ledger)))
        total = (self.factor * sum((i + 1) * self.weight(v) for i, v in enumerate(values))) % 11
        return list(range(total % 5)) if self.manifest.contract.output.startswith("list") else total


def drawn_route(draw: random.Random, output: str, depth: int, trace: list[Any], given: tuple[str, ...]) -> Any:
    """A route from the types ``given``, in which lists are mapped and experts have up to three arguments."""
    if output in given and (depth == 0 or draw.random() < 0.3):
        return Given(output)
    if output == "list[n]" and depth > 0 and draw.random() < 0.6:
        return Map("n", drawn_route(draw, "n", depth - 1, trace, ("n",)), drawn_route(draw, "list[n]", depth - 1, trace, given))
    inputs = tuple(draw.choice([t for t in ("n", "list[n]") if t in given or depth > 0]) for _ in range(draw.randrange(1, 4)))
    expert = Drawn(f"expert{draw.randrange(10**9)}", inputs, output, draw, trace)
    return Apply(expert, tuple(drawn_route(draw, t, max(depth - 1, 0), trace, given) for t in inputs))


@pytest.mark.parametrize("seed", range(400))
def test_random_routes_are_answered_charged_and_kept_as_python_did(seed: int) -> None:
    draw, trace, told = random.Random(seed), [], []
    plan = drawn_route(draw, draw.choice(("n", "list[n]")), 3, trace, ("n", "list[n]"))
    rows = [(draw.randrange(4), [draw.randrange(4) for _ in range(draw.randrange(4))]) for _ in range(draw.randrange(7))]
    demand = draw.choice((None, None, NOTHING, SequenceDemand(lambda i, n: None if i else NOTHING)))
    rate, accounted = draw.choice((None, 0.0, 1.0)), draw.random() < 0.7
    for compiled in (compile_route, reference.compile_route):
        trace.clear()
        cache = None if rate is None else ResultCache(check_rate=rate)
        ledgers = [RiskLedger() for _ in rows] if accounted else None
        names = {id(ledger): place for place, ledger in enumerate(ledgers or ())}
        run = compiled(plan, ("n", "list[n]"), demand)
        answers = [run(rows, cache=cache, ledgers=ledgers) for _ in range(2)]
        charges = [(ledger.charge, ledger.uncertified, [(e.manifest.module_id, repr(v), r) for e, v, r in ledger.entries])
                   for ledger in ledgers or ()]
        asked = sorted((name, values, names.get(ledger)) for name, values, ledger in trace)
        told.append((answers, charges, asked, None if cache is None else (len(cache), cache.checks)))
    assert told[0] == told[1]


def test_what_an_expert_raises_ends_the_run() -> None:
    def fails(text: str) -> int:
        raise LookupError(text)

    after = Expert("after", (LENGTH, LENGTH), TOTAL, lambda *values: 0)
    first, second = Expert("first", (TEXT,), LENGTH, fails), Expert("second", (TEXT,), LENGTH, len)
    plan = Apply(after, (Apply(first, (Given(TEXT),)), Apply(second, (Given(TEXT),))))
    with pytest.raises(LookupError, match="a"):
        compile_route(plan, (TEXT,))([("a",), ("b",)])
    assert (first.calls, second.calls, after.calls) == (1, 0, 0)
    with pytest.raises(ValueError, match="not available"):
        compile_route(plan, (WORD,))([("a",)])
    with pytest.raises(ValueError, match="inputs per row"):
        compile_route(plan, (TEXT,))([("a", "b")])


def test_a_batch_form_answers_every_row() -> None:
    short = Batched("short", (TEXT,), LENGTH, len)
    short.invoke_batch = lambda column: [0]
    with pytest.raises(ValueError, match="gave 1 outputs for 2 rows"):
        compile_route(Apply(short, (Given(TEXT),)), (TEXT,))([("a",), ("b",)])
