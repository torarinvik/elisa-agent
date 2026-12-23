"""Native learning by parts against its Python reference: every answer, part, case sent and record."""

from __future__ import annotations

import pickle
import random
from collections.abc import Hashable, Mapping, Sequence
from operator import eq
from typing import Any

import pytest
from damaged import refused_when_damaged
from reference import exchange as reference
from repeated import growth

from nca import native
from nca.learning import exchange as learning
from nca.learning.exchange import Amended, ByParts, Kept, Part

pytestmark = pytest.mark.skipif(native.load("parts") is None, reason="needs the native parts kernel")
Met = tuple[int, ...]


class Table:
    """The rule that reads the fewest of a tuple's numbers and is wrong on the fewest cases."""

    def __init__(self, cases: Sequence[tuple[Met, Hashable]]) -> None:
        width = len(cases[0][0]) if cases else 0
        tried = []
        for asks in [(), *((place,) for place in range(width)), tuple(range(width))]:
            rows: dict[Met, Hashable] = {}
            wrong = sum(rows.setdefault(tuple([met[place] for place in asks]), value) != value for met, value in cases)
            tried.append((wrong, len(tried), asks, rows))
        _, _, self.asks, self.rows = min(tried)
        self.usual = cases[0][1] if cases else None

    def __call__(self, met: Met) -> Hashable:
        return self.rows.get(tuple([met[place] for place in self.asks]), self.usual)

    def __repr__(self) -> str:
        return repr((self.asks, list(self.rows.items()), self.usual))


def told(part: Part[Met]) -> tuple[Any, ...]:
    """A part with its rule as text; of cases put over a rule more than once, the later stand."""
    says, over = part.says, {}
    while isinstance(says, Amended):
        says, over = says.rule, {**says.over, **over}
    return part.place, repr(says), sorted(over.items()), part.cases, part.asked, part.right


def one_of(given: Hashable, held: Hashable) -> bool:
    return given in held if isinstance(held, tuple) else given == held


def as_it_is(rule: Table, place: Hashable) -> Table:
    return rule


def questions(rule: Table) -> int:
    return len(rule.asks)


class World:
    """Learners of made-up answers whose places turn on some of the numbers met, and everything they say."""

    def __init__(self, module: Any, seed: int) -> None:
        source = self.source = random.Random(seed)
        self.width, self.exchange = source.randint(1, 3), module.exchange
        self.names = [source.choice((place, str(place), (place,))) for place in range(source.randint(1, 5))]
        self.kinds = [(source.randrange(self.width + 1), source.randrange(3)) for _ in self.names]
        self.right = source.choice((eq, one_of))
        self.stubborn = {name for name in self.names if source.random() < .1}
        self.kept = module.Kept(as_it_is, repr, questions) if source.random() < .5 else None
        self.learners = [module.ByParts(self.fit, questions, self.apart, self.together, self.cases(6), self.right,
                                        self.kept if source.random() < .7 else None) for _ in range(source.randint(1, 4))]
        self.said: list[Any] = []

    def fit(self, place: Hashable, cases: Sequence[tuple[Met, Hashable]]) -> Table:
        return Table([(met, "never") for met, _ in cases] if place in self.stubborn else cases)

    def apart(self, met: Met, answer: Hashable) -> Mapping[Hashable, Hashable] | None:
        return None if sum(met) % 5 == 4 else dict(answer)  # type: ignore[call-overload]

    def together(self, met: Met, parts: Mapping[Hashable, Hashable]) -> Hashable:
        return None if sum(met) % 6 == 1 else tuple(parts.items())

    def answer(self, met: Met) -> tuple[tuple[Hashable, Hashable], ...]:
        values = [(name, (sum(met[:reads]) + kind) % 3) for name, (reads, kind) in zip(self.names, self.kinds, strict=True)]
        return tuple([(name, (value, 9) if kind == 2 else value) for (name, value), (_, kind) in zip(values, self.kinds, strict=True)])

    def met(self) -> Met:
        return tuple(self.source.choices(range(4), k=self.width))

    def cases(self, most: int) -> list[tuple[Met, Hashable]]:
        return [(met, self.answer(met)) for met in [self.met() for _ in range(self.source.randint(0, most))]]

    def offer(self, learner: Any) -> None:
        source, peers = self.source, (None, "one", 0)
        for part in source.choice(self.learners).parts().values():
            self.said.append(learner.offer(part, source.randint(0, 3), source.choice(peers)))
        made: Part[Met] = Part(source.choice(self.names), Table([(self.met(), source.randrange(3))]), source.randrange(12),
                               source.randrange(3), source.choice((eq, one_of)))
        self.said.append(learner.offer(made, source.randint(1, 3), source.choice(peers)))

    def keep(self, learner: Any) -> None:
        if self.kept is not None:
            for part in learner.own().values():
                self.kept.keep(part.says)
            tried = [repr(self.kept.tried(name, learner.held(name), self.right)) for name in self.names]
            self.said.append((list(self.kept.rules), dict(self.kept.times), tried))

    def step(self) -> None:
        source, learner = self.source, self.source.choice(self.learners)
        name = source.choice(self.names)
        chosen = source.randrange(5)
        if chosen == 0:
            learner.learn(self.cases(4))
        elif chosen == 1:
            self.offer(learner)
        elif chosen == 2:
            self.keep(learner)
        elif chosen == 3:
            learner.challenged(name, [(met, dict(answer)[name]) for met, answer in self.cases(3)])
        else:
            self.said.append(self.exchange(self.learners, source.randint(0, 3), source.choice((None, 0, 1, 2)),
                                                  source.random() < .5, source.random() < .5))
        self.look(learner)

    def look(self, learner: Any) -> None:
        self.said += [
            learner.says(self.met()), learner.by_parts, list(learner.cases), [learner.believed(peer) for peer in (None, "one", 0, 1)],
            [told(part) for part in learner.own().values()], [told(part) for part in learner.parts().values()], list(learner.taken),
            {place: list(cases) for place, cases in learner.sent.items()}, {peer: list(row) for peer, row in learner.record.items()},
            [part.failed(learner.held(place), self.source.choice((None, 1, 2))) for place, part in learner.parts().items()]]


@pytest.mark.parametrize("seed", range(150))
def test_learners_say_take_and_send_what_the_reference_does(seed: int) -> None:
    worlds = [World(module, seed) for module in (learning, reference)]
    for _ in range(6):
        for world in worlds:
            world.step()
        assert worlds[0].said == worlds[1].said


def test_learners_that_were_saved_go_on_as_the_reference_does() -> None:
    for seed in range(150):
        world, other = World(learning, seed), World(reference, seed)
        for _ in range(6):
            opened = pickle.loads(pickle.dumps(world))
            assert [learner.__getstate__()["_learner"] for learner in opened.learners] == [
                learner.__getstate__()["_learner"] for learner in world.learners]
            world = opened
            world.step()
            other.step()
            assert world.said == other.said, seed


def test_damaged_learners_and_kept_rules_are_refused() -> None:
    kernel, refused = native.required("parts"), [0, 0]
    for seed in range(30):
        world = World(learning, seed)
        for _ in range(6):
            world.step()
        refused[0] += refused_when_damaged(world.learners[0].__getstate__()["_learner"], kernel.resumed, kernel.SavedLearnerError, 200)
        if world.kept is not None and world.kept.rules:
            refused[1] += refused_when_damaged(world.kept._order.__getstate__(), kernel.resumed_rules, kernel.SavedLearnerError, 200)
    assert min(refused) > 0


def test_what_a_callers_function_raises_reaches_the_caller_and_the_learner_goes_on() -> None:
    def fit(place: Hashable, cases: Sequence[tuple[Met, Hashable]]) -> Table:
        if len(cases) == 2:
            raise LookupError("two")
        return Table(cases)

    learner: ByParts[Met, tuple[int, ...]] = ByParts(fit, lambda rule: 0, lambda met, answer: dict(enumerate(answer)), lambda met, parts: tuple(parts.values()))
    learner.learn([((0,), (1, 2))])
    with pytest.raises(LookupError, match="two"):
        learner.learn([((1,), (1, 2))])
    learner.learn([((2,), (1, 2))])
    assert learner.says((5,)) == (1, 2) and len(learner.held(0)) == 3
    with pytest.raises(TypeError):
        learner.learn([(([],), (1, 2))])  # type: ignore[list-item]


def test_a_negative_number_of_cases_to_send_back_is_refused() -> None:
    with pytest.raises(ValueError, match="fewer than none"):
        learning.exchange([], most=-1)


def test_a_kept_rule_counts_by_its_name() -> None:
    kept: Kept[Met] = Kept(lambda rule, place: rule, lambda rule: rule.asks, lambda rule: len(rule.asks))  # type: ignore[attr-defined]
    first, second = Table([((0,), 1)]), Table([((0,), 2)])
    kept.keep(first)
    kept.keep(second)
    assert kept.times == {(): 2} and kept.rules == {(): first}


PREPARE = """
from nca.learning.exchange import ByParts, Part, exchange
rows = {met: met % 7 for met in range(300)}
def learner(first):
    return ByParts(lambda place, cases: rows.__getitem__, lambda rule: 1, lambda met, answer: answer, lambda met, parts: parts,
                   [(met, {place: met % 7 for place in range(5)}) for met in range(first, first + 100)])
pair = [learner(0), learner(100)]
"""


@pytest.mark.parametrize("step", (
    "exchange(pair)", "learner(0).says(3)", "pair[0].challenged(1, [(200, 200 % 7)])",
    "pair[0].offer(Part(0, {**rows, 5: 0}.__getitem__, 1000 + number, 1), by=0), pair[0].learn([])"))
def test_long_use_takes_no_more_memory(step: str) -> None:
    assert growth(PREPARE, step, 200, 3000) < .1
