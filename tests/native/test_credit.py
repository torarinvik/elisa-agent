"""The native learner of proposed ways against its Python reference: every belief, value, table and refusal."""

from __future__ import annotations

import copy
import gc
import random
import sys
from collections.abc import Callable, Hashable, Iterable
from typing import Any

import pytest
from damaged import refused_when_damaged
from reference.learning.exchange import Proposed as Reference
from reference.learning.exchange import least_met as reference_least_met
from repeated import growth

from nca import native
from nca.learning.exchange import Proposed, least_met

pytestmark = pytest.mark.skipif(native.load("credit") is None, reason="needs the native credit kernel")
VALUES: tuple[Hashable, ...] = (0, 1, "a", (1, 2), None, 2.5, "b", -3)
Place = tuple[str, ...]
Way = tuple[str, ...]


def wider(place: Place) -> list[Place]:
    return [place[:count] for count in range(len(place) - 1, 0, -1)]


class World:
    """Ways that write made-up values, places in a tree and learners with random settings."""

    def __init__(self, seed: int, learner: Callable[..., Any]) -> None:
        self.source, self.seed = random.Random(seed), seed
        source = self.source
        self.names = "abc"[:source.randint(1, 3)]
        self.ways = list(dict.fromkeys(tuple(source.choices("xyz", k=source.randint(1, 3))) for _ in range(source.randint(1, 9))))
        self.known = source.randint(1, len(self.ways))
        self.borne, self.values, self.skipped = source.random() < .5, VALUES[:source.randint(2, 8)], source.random() * .6
        parted = source.random() < .4
        options = {
            "weight": source.choice((3.0, 1.0, .5)), "rounds": source.choice((3, 3, 1, 0)), "wider": wider,
            "chance": source.choice((1.0, .25)), "hold": source.choice((10.0, 1.0)),
            "trust": source.choice((None, None, 3.0, 1, (3.0, .1, 100.0), (.1, 10.0))),
            "parts": (lambda way: [("letter", one) for one in way] + [("size", len(way))]) if parted else None}
        first = (lambda part: .25 if part[0] == "letter" else .5) if parted else (lambda way: .5 ** len(way))
        self.learners = [learner(self.propose, first, **options) for _ in range(2)]

    def propose(self, place: Hashable, met: int) -> Iterable[tuple[Hashable, ...]]:
        chance = random.Random(f"{self.seed}{place if met % 2 else ''}{met}")
        for number, way in enumerate(self.ways[:self.known]):
            if chance.random() >= self.skipped:
                value = self.values[(number * met + chance.randrange(2)) % len(self.values)]
                yield (way, value, chance.randrange(-1, 5)) if self.borne else (way, value)

    def place(self) -> Place:
        return tuple(self.source.choices(self.names, k=self.source.randint(1, 3)))

    def case(self) -> tuple[Place, int, Hashable]:
        place, met = self.place(), self.source.randrange(12)
        written = [way[1] for way in self.propose(place, met)]
        return place, met, self.source.choice([*written, *written, *VALUES[:2]])

    def table(self) -> tuple[dict[Hashable, float], dict[tuple[Hashable, Hashable], float]]:
        """A table that no learner made."""
        places: list[Hashable] = [None, *dict.fromkeys(self.place() for _ in range(self.source.randrange(5)))]
        return ({place: self.source.choice((0.0, 5, 50.0)) for place in places},
                {(place, way): self.source.choice((.3, 25.0, 50.0)) for place in [*places, self.place()]
                 for way in self.source.sample(self.ways, self.source.randint(0, len(self.ways)))})

    def run(self, between: Callable[[Any], Any] = lambda learner: learner) -> list[object]:
        """What the learners say while they learn, where ``between`` may put others in their places at any time."""
        log: list[object] = []
        for _ in range(self.source.randint(1, 6)):
            self.learners = list(map(between, self.learners))
            learner, chance = self.source.choice(self.learners), self.source.random()
            if chance < .55:
                learner.learn([self.case() for _ in range(self.source.randrange(9))])
            else:
                self.known = len(self.ways) if self.source.random() < .3 else self.known
                log.append(learner.take(*(self.learners[learner is self.learners[0]].table() if chance < .8 else self.table())))
            log += [[list(rows.items()) for rows in learner.table()], learner.seen, learner.credit, learner.trust]
            for place, met in [(self.place(), self.source.randrange(14)) for _ in range(4)]:
                way = self.source.choice(self.ways)
                log += [learner.writes(place, met), learner.believed(place, way, met % 3), learner.guess(way)]
        return log


def close(one: object, other: object) -> bool:
    """Whether two logs are the same, but for the rounding of sums whose order the reference leaves open."""
    if isinstance(one, float) and isinstance(other, float):
        return one == pytest.approx(other, rel=1e-9, abs=1e-12)
    if isinstance(one, list | tuple) and isinstance(other, list | tuple):
        return len(one) == len(other) and all(map(close, one, other))
    if isinstance(one, dict) and isinstance(other, dict):
        return close(list(one.items()), list(other.items()))
    return one == other


def test_random_learners_believe_write_and_take_as_the_reference_does() -> None:
    for seed in range(1500):
        assert close(World(seed, Proposed).run(), World(seed, Reference).run()), seed


def reopened(learner: Proposed[int]) -> Proposed[int]:
    """The learner saved and opened again, with dictionaries and cases of its own, which saves as it was saved."""
    opened = copy.copy(learner)
    for name in ("cases", "_places", "_ways", "_kinds", "_slots"):
        setattr(opened, name, copy.copy(getattr(learner, name)))
    assert opened._learner is not learner._learner
    assert opened.__getstate__()["_learner"] == learner.__getstate__()["_learner"]
    return opened


def test_a_learner_that_was_saved_goes_on_as_if_it_had_not_been(monkeypatch: pytest.MonkeyPatch) -> None:
    for most, seeds in ((65536, 600), (2, 200)):
        monkeypatch.setattr("nca.learning.exchange._MOST_ASKED", most)
        for seed in range(seeds):
            assert World(seed, Proposed).run(reopened) == World(seed, Proposed).run(), seed


def test_a_damaged_learner_is_refused() -> None:
    kernel, whole = native.required("credit"), 0
    for seed in range(20):
        world = World(seed, Proposed)
        world.run()
        image = world.learners[0].__getstate__()["_learner"]
        whole += refused_when_damaged(image, kernel.resumed, kernel.SavedLearnerError, 300)
    assert whole > 0


def test_asking_about_ever_new_names_is_forgotten_and_what_was_learned_stays(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr("nca.learning.exchange._MOST_ASKED", 50)
    learner: Proposed[int] = Proposed(lambda place, met: [(met % 2, met), (("new", met), -met)], lambda way: .4, wider=lambda place: [place // 10])
    learner.learn([(place, met, met) for place in range(3) for met in range(1, 6)])
    before = learner.believed(1, 1), learner.table()
    for met in range(6, 2000):
        assert learner.writes(met, met) == met
    assert len(learner._ways) < 100 and len(learner._places) < 100
    assert (learner.believed(1, 1), learner.table()) == before


def test_a_failing_proposal_teaches_nothing_and_settings_that_leave_no_belief_are_refused() -> None:
    def propose(place: Hashable, met: int) -> list[tuple[str, int]]:
        if met < 0:
            raise LookupError(met)
        return [("same", met)]
    learner: Proposed[int] = Proposed(propose, lambda way: .5)
    with pytest.raises(LookupError):
        learner.learn([("p", 1, 1), ("p", -1, 1)])
    assert learner.cases == [] and learner.seen == {}
    learner.learn([("p", 1, 1)])
    assert learner.seen == {"p": 1, None: 1}
    for wrong in ({"weight": 0.0}, {"trust": 0.0}, {"trust": (1.0, -1.0)}, {"rounds": -1}, {"hold": 0.0, "parts": lambda way: ()}):
        with pytest.raises(ValueError, match="must be positive"):
            Proposed(propose, lambda way: .5, **wrong)


def test_the_inputs_least_met_are_those_the_reference_chooses() -> None:
    for seed in range(1000):
        source = random.Random(seed)
        kinds, values = source.randint(1, 4), ("a", 1, 1.0, True, ("b", 2), *range(source.randint(1, 8)))

        def drawn(count: int, source: random.Random = source, kinds: int = kinds,
                  values: tuple[Hashable, ...] = values) -> list[tuple[int, list[tuple[int, Hashable]]]]:
            return [(name, [(source.randrange(kinds), source.choice(values)) for _ in range(source.randint(0, 5))]) for name in range(count)]
        pool, met = drawn(source.randint(0, 25)), drawn(source.randint(0, 4))
        where = source.choice((None, lambda reading: reading[0], lambda reading: reading[1]))
        count = source.randint(0, 12)
        chosen = least_met(pool, iter(met), lambda one: iter(one[1]), count, where)
        assert chosen == reference_least_met(pool, iter(met), lambda one: iter(one[1]), count, where), seed

    def read(one: int) -> list[int]:
        raise LookupError(one)
    with pytest.raises(LookupError):
        least_met([1], [], read, 1)


@pytest.mark.skipif(sys.platform == "win32", reason="reads the process's memory")
def test_learning_and_taking_again_and_again_keep_no_memory() -> None:
    peers = """
from nca.learning.exchange import Proposed
def peer():
    learner = Proposed(lambda place, met: [(("way", way), met * way % 7, way % 3) for way in range(20)], lambda way: .5,
                       wider=lambda place: [place[:1]] if len(place) > 1 else [], trust=(3., .1, 100.))
    learner.learn([((case % 3, case % 20), case, 2 * case % 7) for case in range(200)])
    return learner
one, other = peer(), peer()
table = other.table()
"""
    assert growth(peers, "one.take(*table)", 100, 1500) < .1
    assert growth(peers, "one.learn([])", 100, 1500) < .1


def test_the_values_met_are_released() -> None:
    class Value:
        alive = 0

        def __init__(self) -> None:
            Value.alive += 1

        def __del__(self) -> None:
            Value.alive -= 1
    learner: Proposed[int] = Proposed(lambda place, met: [("fresh", Value()), ("other", Value(), 1)], lambda way: .5)
    learner.learn([("p", met, 0) for met in range(50)])
    for met in range(50):
        learner.writes("p", met)
    gc.collect()
    assert Value.alive == 0
