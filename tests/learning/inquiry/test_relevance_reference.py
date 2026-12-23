"""The native learner of relevance against §53 written out in Python: the same votes, choices, directions and sets."""

import pickle
from collections.abc import Hashable
from random import Random
from typing import Any

import pytest
from learner_references import ReferenceRelevance

from nca.learning.relevance import Relevance

OPTIONS = ("always", "ordered", "apart", "odds", "keep", "negligible")
# Equal values of different types are one reading, and codes stand for values that no machine word holds.
READINGS: tuple[tuple[Hashable, ...], ...] = ((0, 1, 2), (0, 1, 1.0, True, False), ("a", None, ("b", 1)), (2**63, -5, 2**70), (7,))
COMPARED: tuple[tuple[Any, ...], ...] = ((0, 1, 2, 3), (0.5, 1, 2.5, -3), (-(2**64), 0, 2**64), ("a", "b", "c"), (7,))
Observation = tuple[Hashable, ...]


class Situations:
    """Random observations of a few components and random settings, of which only those named depart from the plain ones."""

    def __init__(self, seed: int, named: tuple[str, ...]) -> None:
        self.rng = Random(seed)
        components = self.rng.randrange(1, 6)
        places = self.rng.sample(range(components), components)
        split = self.rng.randrange(1, components + 1) if "always" in named else 0
        stop = split + self.rng.randrange(components - split + 1) if "ordered" in named else split
        self.ordered = places[split:stop]
        self.settings: dict[str, Any] = {"components": components, "largest": self.rng.randrange(4), "always": places[:split],
                                         "ordered": self.ordered, "apart": "apart" in named, "odds": "odds" in named}
        self.settings |= {"keep": self.rng.choice([0.3, 0.5, 0.95])} if "keep" in named else {}
        self.settings |= {"negligible": 0.2} if "negligible" in named else {}
        self.pools = [self.rng.choice(COMPARED if place in self.ordered else READINGS) for place in range(components)]

    def seen(self) -> Observation:
        return tuple(self.rng.choice(pool) for pool in self.pools)

    def pairs(self) -> list[tuple[Observation, str]]:
        return [(self.seen(), self.rng.choice("lru")) for _ in range(self.rng.choice([1, 2, 6]))]

    def learners(self) -> tuple[Relevance, ReferenceRelevance]:
        return Relevance(**self.settings), ReferenceRelevance(**self.settings)


def taught(world: Situations, learner: Relevance, reference: ReferenceRelevance, steps: int) -> Relevance:
    """Teach both the same and compare all they say on the way. The learner is saved and read back now and then."""
    rng, guesses, others = world.rng, Random(3), Random(3)
    for step in range(steps):
        pairs = world.pairs()
        assert [learner.votes(*pair) for pair in pairs] == [reference.votes(*pair) for pair in pairs]
        assert learner.choose(pairs, guesses) == reference.choose(pairs, others)
        observation, action = pairs[0]
        good = (world.pools[0].index(observation[0]) % 2 == 0) != (rng.random() < 0.15)
        better = world.seen()
        for one in (learner, reference):
            one.judge(observation, action, good)
            if step % 3 == 0:
                one.prefer(better, [seen for seen, _ in pairs], action)
        assert [learner.direction(index) for index in world.ordered] == [reference.direction(index) for index in world.ordered]
        assert learner.surviving(better, action) == reference.surviving(better, action)
        assert learner.judgements == reference.judgements
        if step % 17 == 16:
            learner = pickle.loads(pickle.dumps(learner))
    assert learner.history == reference.history
    assert learner.family == reference.family
    return learner


@pytest.mark.parametrize("named", [(), *((option,) for option in OPTIONS), ("always", "ordered", "keep"), ("apart", "odds"), OPTIONS])
@pytest.mark.parametrize("seed", range(6))
def test_the_native_learner_answers_as_the_reference(seed: int, named: tuple[str, ...]) -> None:
    world = Situations(seed, named)
    taught(world, *world.learners(), 40)


def test_sets_refuted_long_ago_do_not_change_a_long_run() -> None:
    world = Situations(11, ("always", "ordered", "keep"))
    taught(world, *world.learners(), 1500)


def test_a_learner_saved_before_its_state_was_native_goes_on_as_it_was() -> None:
    world = Situations(4, OPTIONS)
    learner, reference = world.learners()
    taught(world, learner, reference, 60)
    state = {name: value for name, value in reference.__dict__.items() if name not in ("readers", "_contexts")}
    resumed = Relevance.__new__(Relevance)
    resumed.__setstate__(state)
    taught(world, resumed, reference, 40)


def test_a_damaged_learner_is_refused() -> None:
    learner = Relevance(2, largest=1)
    learner.judge((1, 2), "take", True)
    state = learner.__getstate__()
    for place in range(0, len(state["learner"]), 7):
        image = bytearray(state["learner"])
        image[place] ^= 1
        with pytest.raises(ValueError, match="damaged"):
            Relevance.__new__(Relevance).__setstate__(state | {"learner": bytes(image)})
    with pytest.raises(ValueError, match="damaged"):
        Relevance.__new__(Relevance).__setstate__(state | {"learner": b""})


def test_a_refused_judgement_teaches_nothing() -> None:
    learner = Relevance(2, largest=2)
    learner.judge((0, 1), "take", True)
    for observation in ((0,), (0, 1, 2)):
        with pytest.raises(ValueError, match="2 components"):
            learner.judge(observation, "take", False)
    with pytest.raises(TypeError):
        learner.judge((0, []), "take", False)
    assert learner.judgements == 1 and learner.votes((0, 1), "take") == (4.0, 0.0)
