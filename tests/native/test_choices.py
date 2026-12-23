"""The experts asked at a step, against the same choosers written in Python (THEORY §83, §84, §87.5)."""
from __future__ import annotations

import random
from collections.abc import Mapping, Sequence
from typing import Any

import pytest
from reference import choosers as reference

from nca import choosing, native
from nca.choosing import Records, Routed
from nca.exploring import Exploring, Weighing
from nca.memory import WorkingMemory
from nca.thinking import Opinion, Thresholds, think

pytestmark = pytest.mark.skipif(native.load("choosing") is None, reason="the choosing kernel is not built")
NAMES = "abcdef"


def memory(seen: int) -> WorkingMemory:
    held = WorkingMemory({"seen": 1})
    held.write("seen", seen)
    return held


class Knows:
    """Answers the situations that it knows, more or less surely."""

    def __init__(self, known: frozenset[int], chance: float, cost: float) -> None:
        self.known, self.chance, self.cost = known, chance, cost

    def think(self, held: WorkingMemory) -> Opinion:
        seen = held.back("seen", 0)
        return Opinion([self.chance], [(seen, self.chance)]) if seen in self.known else Opinion()


class Leads:
    """Leads to the experts of another chooser, in the same situation or in one that it makes."""

    def __init__(self, chooser: Any, by: int, cost: float) -> None:
        self.chooser, self.by, self.cost = chooser, by, cost

    def route(self, held: WorkingMemory) -> Routed | None:
        if self.by < 0:
            return None
        return Routed(self.chooser, memory(held.back("seen", 0) + self.by) if self.by else held)


class Stated:
    """Chances for experts by their names."""

    def __init__(self, stated: Mapping[str, float]) -> None:
        self.stated = stated

    def chances(self, _held: WorkingMemory, names: Sequence[str]) -> list[float]:
        whole = sum(self.stated[name] for name in names) or 1.0
        return [self.stated[name] / whole for name in names]


def world(kind: Any, seed: int) -> tuple[Any, list[Exploring], list[Records]]:
    """A chooser with others behind its routers, some of which share an allowance."""
    draw = random.Random(seed)
    explorings = [Exploring(Weighing(draw.choice([0.0, 2.0])), {"some": lambda name: float(name in "bd"), "all": lambda _name: 0.5},
                            rate=draw.choice([0.0, 0.1, 0.5]), cap=1.0, start=draw.choice([0.0, 0.4]), trust=draw.choice([0.3, 1.0]), pace=0.3)
                  for _ in range(2)]
    records = [Records() for _ in range(2)]

    def chooser(depth: int) -> Any:
        experts: dict[str, Any] = {}
        for name in draw.sample(NAMES, draw.randint(0 if depth else 2, len(NAMES))):
            cost = draw.choice([0.0, 1.0, 1.0, 2.5])
            if depth < 2 and draw.random() < 0.4:
                experts[name] = Leads(chooser(depth + 1), draw.choice([-1, 0, 0, 1]), cost)
            else:
                experts[name] = Knows(frozenset(draw.sample(range(6), draw.randint(0, 2))), draw.choice([0.2, 0.6, 0.9]), cost)
        fitting = [name for name in NAMES if draw.random() < 0.9]
        return kind(experts, None if draw.random() < 0.3 else Stated({name: draw.choice([0.0, 0.2, draw.random()]) for name in NAMES}),
                    fits=None if draw.random() < 0.5 else lambda _held: fitting, count=draw.choice([None, None, 1, 3]),
                    records=draw.choice([None, *records]), exploring=draw.choice([None, *explorings]))
    return chooser(0), explorings, records


@pytest.mark.parametrize("seed", range(400))
def test_experts_are_asked_as_by_the_choosers_written_in_python(seed: int) -> None:
    ours, theirs = world(choosing.Chooser, seed), world(reference.Chooser, seed)
    draw = random.Random(-seed - 1)
    for _ in range(12):
        held, rule = memory(draw.randrange(4)), Thresholds(prob=draw.choice([0.0, 0.5, 0.7]))
        limits: dict[str, Any] = {"budget": draw.choice([3.0, 8.0, float("inf")]), "passes": draw.choice([1, 1, 2])}
        assert [name for name, _ in ours[0].offers(held)] == [name for name, _ in theirs[0].offers(held)]
        choices = [one[0].at(held) for one in (ours, theirs)]
        thoughts = [think(choice, held, rule, **limits) for choice in choices]
        assert thoughts[0] == thoughts[1]
        assert choices[0].asked == choices[1].asked and choices[0].held == choices[1].held
        assert choices[0].explored == [path for path, _ in choices[1].explored]
        paid = draw.choice([0.0, 0.5, 1.0])
        assert ours[0].judge(choices[0], thoughts[0], paid) == theirs[0].judge(choices[1], thoughts[1], paid)
        for mine, other in zip(ours[1], theirs[1], strict=True):
            assert (mine.allowance, mine.given_up, mine.trust) == (other.allowance, other.given_up, other.trust)
        for mine, other in zip(ours[2], theirs[2], strict=True):
            assert [mine.belief(name) for name in NAMES] == [other.belief(name) for name in NAMES]


def test_what_a_caller_raises_ends_the_step() -> None:
    def failing(_name: object) -> float:
        raise LookupError("not known")

    experts = {name: Knows(frozenset(), 1.0, 1.0) for name in "ab"}
    exploring = Exploring(Weighing(), {"doubt": failing}, rate=0.1, cap=1.0)
    held = memory(0)
    with pytest.raises(LookupError, match="not known"):
        think(choosing.Chooser(experts, exploring=exploring).at(held), held)
    with pytest.raises(LookupError, match="not known"):
        think(choosing.Chooser(experts, fits=failing).at(held), held)  # type: ignore[arg-type]
