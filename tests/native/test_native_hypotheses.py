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
from nca.exploring.worth import Weighing
from nca.memory import Store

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
    5e-324, 1.7976931348623157e308, .1, True, False, None, (), ((1, (2.5, "x")), None), nested(100),
    math.nan, (math.inf,), "\ud800", ("a", "\udfff"), b"bytes", frozenset(), 2j, HERE, (1, HERE)), ids=lambda value: ascii(value)[:30])
def test_every_value_is_kept_or_refused_as_by_the_reference(value: Hashable, named: bool) -> None:
    assert entry(hypotheses, value, named) == entry(reference, value, named)


def test_tuples_deeper_than_a_reader_could_go_are_refused() -> None:
    deep: tuple[Hashable, ...] = ()
    for _ in range(5000):
        deep = (deep,)
    # The reader of canonical JSON follows 256 levels, of which each tuple takes two.
    for tuples in (deep, nested(200)):
        assert entry(hypotheses, tuples, named=False) is entry(hypotheses, tuples, named=True) is RecursionError


def drawn(source: random.Random, depth: int = 3) -> Hashable:
    if depth and source.random() < .4:
        return tuple(drawn(source, depth - 1) for _ in range(source.randrange(4)))
    return source.choice(("", "a\u00e9\n\\\"", "\U0001f600", 0, 1, -1, 10**17, -10**18, 2**63, -2**70, 1.0, -0.0, 1e300, 5e-324, True, False, None))


def test_every_kind_of_value_is_read_back_as_it_was() -> None:
    for seed in range(3000):
        source, store = random.Random(seed), Entries()
        book: Any = hypotheses.Hypotheses(store)  # type: ignore[arg-type]
        book.propose(str(drawn(source)), {drawn(source): drawn(source) for _ in range(source.randrange(5))})
        book.show(drawn(source), drawn(source))
        again, old = hypotheses.Hypotheses(store), reference.Hypotheses(store)  # type: ignore[arg-type]
        assert repr(dict(again.shown)) == repr(dict(book.shown)) and repr(dict(again.proposed)) == repr(dict(book.proposed)), seed
        # Of outcomes that are equal the book gives the first.
        assert dict(book.shown) == old.shown and dict(book.proposed) == old.proposed, seed


@pytest.mark.parametrize("encoded", (
    b"", b"{}", b"[]", b'{"kind":"other"}', b'{"kind":"shown","test":1}', b'{"kind":"shown","outcome":[1],"test":1}', b'{"kind": "shown"}',
    b'{"kind":"proposed","name":1,"rule":[]}', b'{"kind":"proposed","name":"one","rule":[[1]]}', b'{"kind":"proposed","name":"one","rule":{}}',
    b'{"kind":"proposed","name":"one","rule":[[{"$tuple":1},2]]}', b'{"kind":"proposed","name":"one","rule":[[{"other":[]},2]]}',
    b'{"kind":"proposed","name":"one","rule":[[{"$tuple":[],"more":1},2]]}'), ids=bytes.decode)
def test_an_entry_of_no_hypothesis_is_refused(encoded: bytes) -> None:
    store = Entries()
    store.entries = [(0, b'{"kind":"shown","outcome":1,"test":1}'), (1, encoded)]
    with pytest.raises(ValueError, match="entry 1 of the channel 'hypotheses' cannot be read: it is that of no hypothesis"):
        hypotheses.Hypotheses(store)  # type: ignore[arg-type]


def test_a_store_with_an_entry_too_deep_says_which_and_stays_as_it_is(tmp_path: Path) -> None:
    path = tmp_path / "kept"
    store = Store(path, capacity_bytes=1 << 20)
    book = reference.Hypotheses(store)
    book.show("first", 1)
    book.show(nested(200), 2)
    store.close()
    before = {file: file.read_bytes() for file in sorted(tmp_path.rglob("*")) if file.is_file()}
    assert before
    store = Store(path, capacity_bytes=1 << 20)
    with pytest.raises(ValueError, match="entry 1 of the channel 'hypotheses' cannot be read: its values lie in one another more than 256"):
        hypotheses.Hypotheses(store)
    assert len(store.read("hypotheses", 0, 9)) == 2
    store.close()
    assert {file: file.read_bytes() for file in sorted(tmp_path.rglob("*")) if file.is_file()} == before


def test_what_python_calls_equal_is_one_outcome() -> None:
    book: Any = hypotheses.Hypotheses(Entries())  # type: ignore[arg-type]
    book.propose("one", {"a": 1})
    assert not book.propose("one", {"a": True})
    book.show("a", 1.0)
    assert list(book.open()) == ["one"] and book.foretold("a") == {1: 1.0}


def test_what_cannot_be_kept_changes_nothing() -> None:
    class Full(Entries):
        def write(self, entries: list[Any], clock: object) -> None:
            if len(self.entries) == 2:
                raise OSError("full")
            super().write(entries, clock)
    store = Full()
    book: Any = hypotheses.Hypotheses(store)  # type: ignore[arg-type]
    assert book.wonder(lambda shown: iter([("one", {1: 2}), ["two", {1: 3}], ("one", {1: 4})])) == ["one", "two"]
    for keep in (lambda: book.show(5, 6), lambda: book.propose("three", {1: 5}), lambda: book.wonder(lambda shown: [("three", {1: 5})])):
        with pytest.raises(OSError, match="full"):
            keep()
    assert dict(book.shown) == {} and dict(book.proposed) == {"one": {1: 2}, "two": {1: 3}} and [address for address, _ in store.entries] == [0, 1]
    for made in ([("four",)], [("four", {}, 1)]):
        with pytest.raises(ValueError, match="a name and a rule"):
            book.wonder(lambda shown, made=made: made)
    for wrong in ([4], [("four", 4)], 4):
        with pytest.raises((TypeError, AttributeError)):
            book.wonder(lambda shown, wrong=wrong: wrong)
    with pytest.raises(TypeError):
        book.show([], 1)


def test_tests_are_worth_what_the_reference_says() -> None:
    chosen = 0
    for seed in range(1500):
        source = random.Random(seed)
        tests, answers = range(source.randint(1, 6)), "abc"[:source.randint(2, 3)]
        rules = [{test: source.choice(answers) for test in tests if source.random() < .95} for _ in range(source.randint(1, 9))]
        limit, risks = source.random(), [(source.random(), source.choice((0.0, .1))) for _ in tests]
        risk = (lambda test, risks=risks: risks[test]) if source.random() < .5 else None
        prices = [source.choice((0.0, .1, .013)) for _ in tests]
        price, shown = source.choice((.1, prices.__getitem__)), [(source.choice(tests), source.choice(answers))] if source.random() < .3 else []
        concepts: list[Any] = []
        for module, books in ((wondering, hypotheses), (reference, reference)):
            book = books.Hypotheses(Entries())
            for name, rule in enumerate(rules):
                book.propose(str(name), rule)
            for test, outcome in shown:
                book.show(test, outcome)
            concepts.append(module.Wondering(book, lambda _: 0, lambda _: tests, lambda test: SimpleNamespace(type_id=test), price=price,
                                             risk=risk, weighing=Weighing(1.0, limit)))
        memory: Any = SimpleNamespace(scratch=())
        found, right = (concept.think(memory) for concept in concepts)
        assert found.chances == right.chances, seed
        if (asked := [getattr(one, "type_id", one) for one in found.hypotheses or ()]) != [getattr(one, "type_id", one) for one in right.hypotheses or ()]:
            # Equal gains, which rounding set apart in the reference.
            worths = [gain(rules, dict(shown), test) - (price if isinstance(price, float) else price(test)) - (0.0 if risk is None else math.prod(risk(test)))
                      for test in (asked[-1], right.hypotheses[-1].type_id)]
            assert abs(worths[0] - worths[1]) < 1e-12, seed
        chosen += concepts[0]._request is not None
    assert chosen > 200


class Pad(dict[int, object]):
    """What a kernel answered, as a scratchpad has it."""

    read = dict.__getitem__

    def drop(self, name: int) -> None:
        self.pop(name, None)


def wondered(module: Any, books: Any, seed: int) -> list[object]:
    """What a concept holds at each of several steps, with hypotheses made up on the way, and all that it had kept."""
    source, entries, log = random.Random(seed), Entries(), []  # type: ignore[var-annotated]
    tests, answers = range(source.randint(2, 6)), "abc"[:source.randint(2, 3)]
    truth = {test: source.choice(answers) for test in tests}

    def maker(shown: Any) -> list[tuple[str, dict[int, str]]]:
        log.append(dict(shown))
        return [(str(source.randrange(9)), {test: truth[test] if source.random() < .6 else source.choice(answers)
                                            for test in tests if source.random() < .95}) for _ in range(source.randint(0, 5))]
    concept = module.Wondering(books.Hypotheses(entries), lambda memory: memory.wanted, lambda _: tests,
                               lambda test: SimpleNamespace(type_id=test), price=.01, maker=maker if source.random() < .8 else None)
    memory: Any = SimpleNamespace(scratch=Pad(), wanted=0)
    for _ in range(8):
        memory.wanted = source.choice((None, *tests)) if source.random() < .3 else memory.wanted
        opinion = concept.think(memory)
        held = [getattr(one, "type_id", one) for one in opinion.hypotheses or ()]
        log.append((opinion.chances, held))
        if held and isinstance(held[-1], int) and (came := source.random()) < .9:
            memory.scratch[held[-1]] = None if came < .1 else source.choice(answers) if came < .3 else truth[held[-1]]
        if held and isinstance(held[-1], int) and source.random() < .1:
            concept.hypotheses.show(held[-1], concept.hypotheses.shown.get(held[-1], source.choice(answers)))
    return [*log, list(concept.changed), entries.entries]


def test_wondering_over_several_steps_is_that_of_the_reference() -> None:
    apart = 0
    for seed in range(1500):
        found, right = wondered(wondering, hypotheses, seed), wondered(reference, reference, seed)
        first = next((place for place, (one, other) in enumerate(zip(found, right, strict=False)) if one != other), None)
        if first is None:
            assert len(found) == len(right), seed
            continue
        # Equal gains, which rounding set apart in the reference, lead to another test and from there to another way.
        (chances, held), (others, wanted) = found[first], right[first]  # type: ignore[misc]
        assert chances == others and held[:-1] == wanted[:-1] and isinstance(held[-1], int) and isinstance(wanted[-1], int), seed
        apart += 1
    assert apart < 300


def gain(rules: list[dict[int, str]], shown: dict[int, str], test: int) -> float:
    """What a test adds to the chance of the right outcome for test 0, by the definition."""
    left = [rule for rule in rules if 0 in rule and all(rule.get(one, outcome) == outcome for one, outcome in shown.items())]
    outcomes = sorted({rule[test] for rule in left})
    return expected_test_gain([1 / len(left)] * len(left), [[float(rule[test] == outcome) for outcome in outcomes] for rule in left],
                              lambda belief: max(sum(share for share, rule in zip(belief, left, strict=True) if rule[0] == answer) for answer in "abc"), 1, 0.0)


def test_terms_that_no_test_can_have_are_refused() -> None:
    book = hypotheses.Hypotheses(Entries())  # type: ignore[arg-type]
    book.propose("one", {0: "a", 1: "a"})
    book.propose("other", {0: "b", 1: "b"})
    assert book.worth_making(0, iter([0, 1]), .5, Weighing()) == (0,)
    assert book.worth_making(0, [0, 1], .5, Weighing(), price=.5) is None
    assert book.worth_making(0, [0, 1], .5, Weighing(1.0, .1), risk=lambda test: (test == 0, 0.0)) == (1,)
    for price, risk, said in ((math.nan, (0.0, 0.0), "finite"), (0.0, (0.0, math.inf), "finite"), (-1.0, (0.0, 0.0), "chance"),
                              (0.0, (1.5, 0.0), "chance"), (0.0, (0.0,), "a chance and a harm")):
        with pytest.raises(ValueError, match=said):
            book.worth_making(0, [0], .5, Weighing(), price=price, risk=lambda _, risk=risk: risk)  # type: ignore[misc]
    with pytest.raises(LookupError, match="dear"):
        book.worth_making(0, [0], .5, Weighing(), price=_dear)


def _dear(_: Hashable) -> float:
    raise LookupError("dear")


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
