"""Hypotheses kept and tests of them weighed natively against the Python that did it before (§65.3, §87.4 to §87.6)."""

from __future__ import annotations

import math
import random
from collections.abc import Hashable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest
from reference import wondering as reference
from repeated import growth

from nca import native
from nca.evidence.experiments import expected_test_gain
from nca.exploring import hypotheses, wondering
from nca.exploring.hypotheses import Changed

pytestmark = pytest.mark.skipif(native.load("hypotheses") is None, reason="needs the native hypotheses kernel")
HERE = Path(__file__).parent


class Entries:
    """A store of one channel in memory."""

    def __init__(self) -> None:
        self.entries: list[tuple[int, bytes]] = []

    def read(self, _channel: str, _start: int, _end: int) -> list[tuple[int, bytes]]:
        return list(self.entries)

    def write(self, entries: list[Any], _clock: object) -> None:
        self.entries += [(address, encoded) for _, address, encoded, _ in entries]

    def clock(self) -> int:
        return 0


def told(book: Any, tests: list[Hashable]) -> list[object]:
    return [dict(book.shown), dict(book.proposed), book.open(), book.next_test(tests),
            [(book.refuting(name), book.standing(name)) for name in book.proposed]]


def kept(module: Any, seed: int) -> tuple[list[object], list[tuple[int, bytes]]]:
    source = random.Random(seed)
    tests: list[Hashable] = [source.choice((place, str(place), (place, "x"))) for place in range(source.randint(1, 7))]
    outcomes = ("a", "b", 3, None)[:source.randint(2, 4)]
    store, heard = Entries(), []  # type: ignore[var-annotated]
    book = module.Hypotheses(store)

    def rule() -> dict[Hashable, Hashable]:
        return {test: source.choice(outcomes) for test in source.sample(tests, len(tests)) if source.random() < .8}

    for _ in range(source.randint(1, 25)):
        try:
            match source.randrange(4):
                case 0:
                    heard.append(book.show(source.choice(tests), source.choice(outcomes)))
                case 1:
                    heard.append(book.wonder(lambda shown: [(str(source.randrange(9)), rule()) for _ in range(len(shown))]))
                case _:
                    heard.append(book.propose(str(source.randrange(12)), rule()))
        except ValueError as error:
            heard.append((type(error), str(error)))
        heard.append(told(book, source.choices([*tests, "never met"], k=6)))
    assert told(module.Hypotheses(store), tests) == told(book, tests)
    return heard, store.entries


def test_what_is_kept_is_what_the_reference_keeps() -> None:
    for seed in range(1500):
        assert kept(hypotheses, seed) == kept(reference, seed), seed


def entry(module: Any, value: Hashable, named: bool) -> object:
    """What is kept of a value, or the kind of error that refuses it."""
    store = Entries()
    book = module.Hypotheses(store)
    try:
        if named:
            book.propose("escaped \\ \"\n", {value: value})
        else:
            book.show(value, value)
    except (TypeError, ValueError, RecursionError) as error:
        assert not store.entries
        return type(error)
    assert told(module.Hypotheses(store), [value]) == told(book, [value])
    return store.entries


def nested(depth: int) -> tuple[Hashable, ...]:
    return () if not depth else (nested(depth - 1),)


@pytest.mark.parametrize("named", (False, True))
@pytest.mark.parametrize("value", (
    "\"\\/\x00\x1f\x7f\b\t\n\f\r \u2028 \u00e9\u6f22\U0001f600", "", 0, -1, 2**63 - 1, -2**63, 2**63, -2**200, 0.0, -0.0, 1e16, 1e22, 1e-7,
    5e-324, 1.7976931348623157e308, .1, True, False, None, (), ((1, (2.5, "x")), None), nested(200),
    math.nan, (math.inf,), "\ud800", ("a", "\udfff"), b"bytes", frozenset(), 2j, HERE, (1, HERE)), ids=lambda value: ascii(value)[:30])
def test_every_value_is_kept_or_refused_as_by_the_reference(value: Hashable, named: bool) -> None:
    assert entry(hypotheses, value, named) == entry(reference, value, named)


def test_tuples_deeper_than_a_reader_could_go_are_refused() -> None:
    deep: tuple[Hashable, ...] = ()
    for _ in range(5000):
        deep = (deep,)
    assert entry(hypotheses, deep, named=False) is entry(hypotheses, deep, named=True) is RecursionError


def test_tests_are_worth_what_the_reference_says() -> None:
    chosen = 0
    for seed in range(1500):
        source = random.Random(seed)
        tests, answers = range(source.randint(1, 6)), "abc"[:source.randint(2, 3)]
        rules = [{test: source.choice(answers) for test in tests if source.random() < .95} for _ in range(source.randint(1, 9))]
        price, shown = source.choice((0.0, .1, .013)), [(source.choice(tests), source.choice(answers))] if source.random() < .3 else []
        concepts: list[Any] = []
        for module, books in ((wondering, hypotheses), (reference, reference)):
            book = books.Hypotheses(Entries())
            for name, rule in enumerate(rules):
                book.propose(str(name), rule)
            for test, outcome in shown:
                book.show(test, outcome)
            concepts.append(module.Wondering(book, lambda _: 0, lambda _: tests, lambda test: SimpleNamespace(type_id=test), price=price))
        memory: Any = SimpleNamespace(scratch=())
        found, right = (concept.think(memory) for concept in concepts)
        assert found.chances == right.chances, seed
        if (asked := [getattr(one, "type_id", one) for one in found.hypotheses or ()]) != [getattr(one, "type_id", one) for one in right.hypotheses or ()]:
            # Equal gains, which rounding set apart in the reference.
            assert abs(gain(rules, dict(shown), asked[-1]) - gain(rules, dict(shown), right.hypotheses[-1].type_id)) < 1e-12, seed
        chosen += concepts[0]._asked is not None
    assert chosen > 200


def gain(rules: list[dict[int, str]], shown: dict[int, str], test: int) -> float:
    """What a test adds to the chance of the right outcome for test 0, by the definition."""
    left = [rule for rule in rules if 0 in rule and all(rule.get(one, outcome) == outcome for one, outcome in shown.items())]
    outcomes = sorted({rule[test] for rule in left})
    return expected_test_gain([1 / len(left)] * len(left), [[float(rule[test] == outcome) for outcome in outcomes] for rule in left],
                              lambda belief: max(sum(share for share, rule in zip(belief, left, strict=True) if rule[0] == answer) for answer in "abc"), 1, 0.0)


def test_a_test_refused_is_not_worth_making_again() -> None:
    book = hypotheses.Hypotheses(Entries())  # type: ignore[arg-type]
    book.propose("one", {0: "a", 1: "a"})
    book.propose("other", {0: "b", 1: "b"})
    assert book.gains(0, [0, 1, 2]) == [.5, .5, -1.0]
    book.refuse(1)
    assert book.gains(0, [0, 1, 2]) == [.5, -1.0, -1.0] and book.next_test([1]) == 1
    book.show(1, "b")
    assert book.foretold(0) == {"b": 1.0}
    with pytest.raises(Changed):
        book.show(1, "a")
    with pytest.raises(KeyError):
        book.standing("third")


def test_repeated_books_keep_nothing() -> None:
    setup = f"import sys\nsys.path[:0] = {[str(HERE), str(HERE.parent)]}\nfrom test_native_hypotheses import hypotheses, kept"
    assert growth(setup, "kept(hypotheses, number % 60)", 100, 1200) < .3
