"""Native budget sharing, behaviour tables and learner ranking against their Python references, call by call."""

import random
from collections.abc import Callable, Iterator, Sequence
from contextlib import contextmanager
from typing import Any

import pytest

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning.behaviour_table import BehaviourTable, budget_shares
from nca.learning.portfolio import Portfolio
from nca.learning.rounds import Attempt, doubling_rounds, first_of
from nca.runtime import BudgetExceeded, UnresolvedRequest

pytestmark = pytest.mark.skipif(native.load("searches") is None, reason="needs the native searches kernel")
CONTRACT = Contract(("input",), "output")


@contextmanager
def the_reference() -> Iterator[None]:
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(native, "load", lambda name: None)
        yield


def guarded(run: Callable[[], object]) -> object:
    try:
        return run()
    except (ValueError, KeyError, BudgetExceeded) as error:
        return type(error), str(error)


def attempt(source: random.Random, name: object, log: list[object]) -> Attempt[object]:
    """One that reaches its goal at a cost, stops for good, never ends, or reports what cannot be."""
    cost, dies, spent = source.randrange(60), source.randrange(60), [0]
    kind = source.choice(("done", "dies", "both", "never", "never", "lies" if source.random() < .1 else "dies"))

    def go(limit: int) -> tuple[object | None, int]:
        log.append((name, limit))
        if kind in ("done", "both") and limit >= cost:
            spent[0] = max(spent[0], cost)
            return name, spent[0]
        if kind == "lies" and limit > dies:
            return None, source.choice((limit + 1, -1, 1 << 80))
        spent[0] = max(spent[0], dies) if kind in ("dies", "both") and limit > dies else limit
        return None, spent[0]
    return go


def shared(seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    budget = source.choice((0, 1, 7, source.randrange(500)))
    goals = [first_of([attempt(source, (goal, one), log) for one in range(source.randrange(5))])
             if source.random() < .4 else attempt(source, goal, log) for goal in range(source.randrange(6))]
    log.append(guarded(lambda: doubling_rounds(goals, budget)))
    joined = first_of([attempt(source, one, log) for one in range(source.randrange(5))])
    for allowed in [source.randrange(-3, 400) for _ in range(5)]:
        log.append(guarded(lambda allowed=allowed: joined(allowed)))
    return log


def test_attempts_are_asked_as_the_reference_asks_them() -> None:
    for seed in range(1500):
        mine = shared(seed)
        with the_reference():
            assert shared(seed) == mine, seed


def test_a_budget_beyond_the_kernels_numbers_is_as_good_as_none() -> None:
    assert doubling_rounds([lambda limit: ("done", 9) if limit >= 9 else (None, limit)], 1 << 90) == (["done"], 9)


def tabled(seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    values = (0, 1, "a", (1, 2), None)
    log.append(guarded(lambda: budget_shares([source.randrange(10 ** source.randrange(1, 7)) for _ in range(source.randrange(9))],
                                             source.randrange(10 ** source.randrange(1, 15)))))
    table: BehaviourTable[object] = BehaviourTable(range(source.randint(1, 4)), lambda value: value)
    for hypothesis in range(source.randrange(20)):
        outputs = source.choices(values[:3], k=len(table.pool) + (source.random() < .03))
        log.append(guarded(lambda outputs=outputs, hypothesis=hypothesis: table.add(("one", hypothesis), outputs)))
    log += [table.hypotheses, table.vectors]

    def run(hypothesis: object, item: object) -> object:
        log.append((hypothesis, item))
        return values[random.Random(f"{hypothesis}{item}").randrange(3)]
    for _ in range(3):
        log.append(table.narrow([(item, source.choice(values[:3])) for item in range(source.randrange(7))], run))
    return log


def test_tables_and_shares_match_the_reference() -> None:
    for seed in range(1000):
        mine = tabled(seed)
        with the_reference():
            assert tabled(seed) == mine, seed


class Answers:
    def __init__(self, answer: Callable[[Any], Any]) -> None:
        self.answer, self.manifest = answer, Manifest("sample.answers", "1", CONTRACT, effects=frozenset())

    def invoke(self, value: Any) -> Any:
        return self.answer(value)


def ranked(seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]

    def learner(name: int) -> Callable[[Contract, Sequence[Any], Sequence[Any]], Module | None]:
        rate, exhausted = source.random(), source.random() < .03
        refuses, learns = source.random() < .2, source.random() < .8

        def learn(contract: Contract, keys: Sequence[Any], labels: Sequence[Any]) -> Module | None:
            log.append((name, tuple(keys), tuple(labels)))

            def answer(value: Any) -> Any:
                log.append((name, value))
                chance = random.Random(f"{name}{value}").random()
                if exhausted and chance > .9:
                    raise BudgetExceeded("over")
                if refuses and chance > .5:
                    raise UnresolvedRequest("not this one")
                return value + 1 if chance < rate else -1
            return Answers(answer) if learns else None
        return learn
    chosen = Portfolio([(str(name), learner(name)) for name in range(source.randint(1, 6))])
    keys = range(source.randrange(40))
    log.append(guarded(lambda: [build() is None for build in chosen.ranked(CONTRACT, keys, [key + 1 for key in keys]).builders]))
    return [*log, chosen.last, chosen.chosen, chosen.tried]


def test_learners_are_ranked_as_the_reference_ranks_them() -> None:
    for seed in range(1000):
        mine = ranked(seed)
        with the_reference():
            assert ranked(seed) == mine, seed
