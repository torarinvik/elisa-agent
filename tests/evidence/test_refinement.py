"""Having experts do better until an answer risks little enough (§33.3, §34.4)."""
from __future__ import annotations

from random import Random
from typing import Any

import pytest

from nca.abi import Contract, Manifest, Message, Module
from nca.evidence import refine_batch, refine_within
from nca.planner import Apply, Given, Plan


class Reader:
    """Reports a risk that halves with every climb, of which it can make ``most`` for an input."""

    def __init__(self, name: str, risk: float | None, most: int) -> None:
        self.manifest = Manifest(name, "1", Contract(("text",), "text"), effects=frozenset())
        self.reported, self.most = risk, most
        self.levels: dict[str, int] = {}
        self.asked: list[str] = []

    def invoke(self, value: str) -> str:
        return value

    def risk(self, output: str, value: str) -> float | None:
        return None if self.reported is None else self.reported / 2 ** self.levels.get(value, 0)

    def refine(self, value: str) -> bool:
        self.asked.append(value)
        level = self.levels.get(value, 0)
        self.levels[value] = min(level + 1, self.most)
        return level < self.most


def chain(*readers: Any) -> Plan:
    route: Plan = Given("text")
    for reader in readers:
        route = Apply(reader, (route,))
    return route


def within(route: Plan, limit: float) -> tuple[Any, float, int]:
    answer, ledger, runs = refine_within(route, [Message("text", "a", "input")], limit)
    return answer, ledger.charge, runs


def test_the_riskiest_expert_that_can_does_better() -> None:
    fixed, able = Reader("fixed", .5, 0), Reader("able", .25, 2)
    assert within(chain(fixed, able), .625) == ("a", .625, 2)
    assert fixed.asked == able.asked == ["a"]  # The first is asked first, and cannot.
    answer, charge, runs = within(chain(fixed, able), .5)
    assert answer is None and charge == pytest.approx(.5625) and runs == 2


def test_an_expert_without_a_climb_or_a_risk_is_not_asked() -> None:
    sure, plain = Reader("sure", 0., 9), Reader("plain", .5, 9)
    plain.refine = None  # type: ignore[assignment, method-assign]
    assert within(chain(sure, plain), .25) == (None, .5, 1)
    assert sure.asked == []


def test_an_expert_that_reports_nothing_leaves_no_answer() -> None:
    silent, able = Reader("silent", None, 9), Reader("able", .5, 9)
    answer, ledger, runs = refine_within(chain(silent, able), [Message("text", "a", "input")], 1.)
    assert answer is None and ledger.uncertified == ["silent"] and runs == 1 and able.asked == []


def test_rows_share_a_climb_in_a_round() -> None:
    reader = Reader("reader", .5, 3)
    answers, ledgers, rounds = refine_batch(chain(reader), ("text",), [("a",), ("b",), ("a",)], .125)
    assert answers == ["a", "b", "a"] and rounds == 3 and [ledger.charge for ledger in ledgers] == [.125] * 3
    assert reader.asked == ["a", "b"] * 2
    assert refine_batch(chain(reader), ("text",), [], .125) == ([], [], 0)
    answers, _, rounds = refine_batch(chain(reader), ("text",), [("a",), ("c",)], .0625)
    assert answers == ["a", "c"] and rounds == 4


class Plain:
    """A value without a digest."""

    def __init__(self, able: bool) -> None:
        self.able = able


def test_inputs_without_a_digest_are_asked_about_apart() -> None:
    reader: Any = Reader("reader", .5, 1)
    reader.refine = lambda value: value.able and Reader.refine(reader, value)
    rows = [(Plain(False),), (Plain(True),)]
    answers, _, rounds = refine_batch(chain(reader), ("text",), rows, .25)
    assert answers == [None, rows[1][0]] and rounds == 2


@pytest.mark.parametrize("seed", range(30))
def test_a_batch_ends_where_its_rows_end_alone(seed: int) -> None:
    """Rows with inputs of their own do not touch each other."""
    random = Random(seed)
    limit = random.choice([.05, .2, .5])
    described = [(random.choice([0., .1, .3, .4]), random.randrange(4)) for _ in range(3)]

    def route() -> Plan:
        return chain(*(Reader(str(place), *one) for place, one in enumerate(described)))

    rows = [(letter,) for letter in "abcd"]
    answers, ledgers, rounds = refine_batch(route(), ("text",), rows, limit)
    alone = [refine_within(route(), [Message("text", row[0], "input")], limit) for row in rows]
    assert answers == [answer for answer, _, _ in alone]
    assert [ledger.charge for ledger in ledgers] == [ledger.charge for _, ledger, _ in alone]
    assert rounds == max(runs for _, _, runs in alone)


def test_what_a_climb_raises_is_passed_on() -> None:
    reader: Any = Reader("reader", .5, 3)

    def refine(value: str) -> bool:
        raise LookupError(value)

    reader.refine = refine
    module: Module = reader
    with pytest.raises(LookupError, match="a"):
        within(chain(module), .1)
    with pytest.raises(LookupError, match="a"):
        refine_batch(chain(module), ("text",), [("a",), ("b",)], .1)
    for wrong in (-.1, float("nan")):
        with pytest.raises(ValueError, match="limit"):
            within(chain(module), wrong)
