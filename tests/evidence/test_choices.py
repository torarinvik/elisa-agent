"""What Elisa chooses from evidence, against the same choices in Python."""

from __future__ import annotations

from random import Random
from typing import Any

import evidence_reference as reference
import pytest

from nca import evidence, native
from nca.abi import Contract, Manifest, Message, Module
from nca.evidence import alternatives, evaluation, experiments, redundancy, verification
from nca.objects import Attestation
from nca.planner import Apply, Given, Plan
from nca.runtime import Invocation, RiskLedger

pytestmark = pytest.mark.skipif(native.load("judging") is None, reason="needs the judging kernel")
BENCH = "sha256:" + "0" * 64


class Expert:
    def __init__(self, name: str, inputs: tuple[Any, ...] = ("a",), output: Any = "b", answer: Any = None, **more: Any) -> None:
        self.manifest = Manifest(name, "1", Contract(inputs, output), effects=frozenset())
        self.identity, self.answer = name, answer
        vars(self).update(more)

    def invoke(self, *given: Any) -> Any:
        return self.answer(*given) if callable(self.answer) else self.answer


class Evaluations:
    """As much of a store as reading evaluations takes."""

    def __init__(self, rows: dict[str, list[bool]]) -> None:
        self.rows = {name: evaluation(name, BENCH, row, "lab") for name, row in rows.items()}

    def attestations(self, subject: str, kind: str | None = None) -> list[Attestation]:
        return [self.rows[subject]] if subject in self.rows else []


def same(call: Any, *given: Any, **more: Any) -> tuple[Any, Any]:
    """What a function and its reference answer or refuse."""
    found = []
    for module in (call, getattr(reference, call.__name__)):
        try:
            found.append(module(*given, **more))
        except (ValueError, KeyError) as error:
            found.append(type(error))
    return found[0], found[1]


def flags(random: Random, count: int, chance: float) -> list[bool]:
    return [random.random() < chance for _ in range(count)]


@pytest.mark.parametrize("seed", range(40))
def test_promotions(seed: int) -> None:
    random = Random(seed)
    length = random.choice([0, 1, 12, 40])
    experts: list[Module] = [Expert(f"e{place}", output=random.choice("bcd")) for place in range(random.randrange(9))]
    chances = [random.choice([.3, .9]) for _ in experts]
    rows = {expert.manifest.module_id: flags(random, length + (random.random() < .02), chance)
            for expert, chance in zip(experts, chances, strict=True) if random.random() < .9}
    found, expected = same(evidence.promote, experts, Evaluations(rows), BENCH, {"lab"}, random.choice([.05, .4, 1e-9]))
    assert found == expected


def test_the_first_of_equal_challengers_is_promoted() -> None:
    experts: list[Module] = [Expert(f"e{place}") for place in range(4)]
    rows = {"e0": [False] * 12, "e1": [False] * 12, "e2": [True] * 12, "e3": [True] * 12}
    library, made = evidence.promote(experts, Evaluations(rows), BENCH, {"lab"})
    assert library == [experts[2], experts[1], experts[0], experts[3]]
    assert [(one.challenger, one.wins, one.losses, one.level) for one in made] == [(experts[2], 12, 0, .05 / 3)]


@pytest.mark.parametrize("seed", range(20))
def test_charges(seed: int) -> None:
    random = Random(seed)
    experts: list[Module] = [Expert(f"e{place}") for place in range(5)]
    ledgers = []
    for _ in range(random.randrange(5)):
        ledger = RiskLedger()
        for _ in range(random.randrange(12)):
            expert, report = random.choice(experts), random.choice([0., .25, .25, random.random()])
            ledger.entries.append((expert, (len(ledger.entries),), report))
            ledger.invocations.append(Invocation(expert, (), None, report))
        ledgers.append(ledger)
    assert evidence.hotspots(ledgers) == reference.hotspots(ledgers)
    for ledger in ledgers:
        assert evidence._most_charged(ledger) == [entry[:2] for entry in sorted(ledger.entries, key=lambda entry: -entry[2])]


def test_samples_keep_each_invocation_with_the_chance_asked() -> None:
    experts: list[Module] = [Expert("a"), Expert("b")]
    ledgers = [RiskLedger(), RiskLedger()]
    for place in range(20_000):
        ledgers[place % 2].invocations.append(Invocation(experts[place % 3 == 0], (place,), None, 0.))
    every = [one for ledger in ledgers for one in ledger.invocations]
    for rate in (.02, .5, .9):
        kept = [evidence.sample_invocations(ledgers, rate, seed) for seed in (0, 1, 2**64 - 1)]
        for one in kept:
            assert abs(len(one) - rate * len(every)) < 5 * (rate * (1 - rate) * len(every)) ** .5
            places = [every.index(invocation) for invocation in one[:50]]
            assert places == sorted(set(places))
        assert [id(one) for one in kept[0]] != [id(one) for one in kept[1]]
        assert [id(one) for one in kept[0]] == [id(one) for one in evidence.sample_invocations(ledgers, rate, 0)]
    assert evidence.sample_invocations(ledgers, 0.) == [] and evidence.sample_invocations(ledgers, 1.) == every
    assert {one.expert.manifest.module_id
            for one in evidence.sample_invocations(ledgers, .5, 3, lambda expert: expert is experts[1])} == {"b"}
    for rate in (-.1, 1.1, float("nan")):
        with pytest.raises(ValueError):
            evidence.sample_invocations(ledgers, rate)


@pytest.mark.parametrize("seed", range(40))
def test_answers_over_alternatives(seed: int) -> None:
    random = Random(seed)
    options = {value: [(random.randrange(4), random.random() / 3) for _ in range(random.randrange(5))] for value in range(6)}
    reports = {value: random.choice([0., .1, 1., None]) for value in range(9)}
    fork = Expert("fork", answer=0, candidates=lambda value: options[value])
    before = Expert("before", ("a",), "a", lambda value: value, risk=lambda _, value: reports[value])
    after = Expert("after", ("b", "a"), "c", lambda one, other: random.choice([one % 2]) + 0 * other,
                   risk=lambda _, one, __: reports[one])
    plan = Apply(after, (Apply(fork, (Apply(before, (Given("a", 0),)),)), Given("a", 0)))
    found, expected = same(alternatives.answer_over_alternatives, plan, ("a",), [(value,) for value in range(6)], random.random())
    assert found == expected
    accepted = [random.random() < .7 for _ in range(6)]
    single = Apply(before, (Given("a", 0),))
    found, expected = same(verification.answer_verified, single, ("a",), [(value,) for value in range(6)], random.random(),
                           lambda value, _: accepted[value], random.choice([0., .1]), random.choice([0., .3, 1.]))
    assert found == expected


def test_answers_without_a_digest_are_alike_only_if_equal() -> None:
    """Their support is not added up as if they were one answer."""
    odd = [object(), object()]
    assert native.required("judging") and alternatives.numbered([odd[0], odd[1], odd[0], 3, 3])[1].tolist() == [0, 1, 0, 2, 2]


@pytest.mark.parametrize("seed", range(40))
def test_rate_tables(seed: int) -> None:
    random = Random(seed)
    values = [random.randrange(9) for _ in range(random.choice([0, 1, 30]))]
    expert = Expert("ranked", alternatives=lambda value: [value, value + 1, value + 2][:value % 4])
    found, expected = same(alternatives.fit_table, expert, values, [random.randrange(11) for _ in values],
                           lambda candidate, label: candidate == label, lambda value: value % 3, random.choice([.1, .01]),
                           random.choice([0, 1, 3]))
    assert found == expected and list(found) == list(expected)


@pytest.mark.parametrize("seed", range(40))
def test_votes(seed: int) -> None:
    random = Random(seed)
    odd = object()
    routes: list[Plan] = [Apply(Expert(f"e{place}", answer=random.choice([1, 2, odd, [1], True])), (Given("a", 0),))
                          for place in range(random.randrange(6))]
    budgets = random.choice([0, 1, 1, 1])
    found, expected = same(redundancy.vote, routes, [Message("a", 1, "input")], budgets)
    assert found == expected


@pytest.mark.parametrize("seed", range(60))
def test_rules_and_tests(seed: int) -> None:
    random = Random(seed)
    tests = "pqrs"[:random.randrange(5)]
    rules = [{test: random.choice([0, 1, "x"]) for test in tests} for _ in range(random.randrange(7))]
    shown = {test: random.choice([0, 1, "x", 9]) for test in tests if random.random() < .4}
    assert experiments.fitting(rules, shown) == reference.fitting(rules, shown)
    assert experiments.splitting(rules, tests) == reference.splitting(rules, tests)
    width, count = random.randrange(1, 5), random.randrange(1, 5)

    def spread(size: int) -> list[float]:
        row = [random.choice([0., random.random()]) for _ in range(size - 1)] + [random.random()]
        return [value / sum(row) * random.choice([1., 1., 1., 1.1 if random.random() < .1 else 1.]) for value in row]

    given = spread(count), [spread(width) for _ in range(count)], lambda belief: max(belief) ** 2, random.randrange(4), .125
    found, expected = same(experiments.expected_test_gain, *given)
    assert found == expected
