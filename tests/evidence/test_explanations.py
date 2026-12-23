"""Competing explanations, revised as evidence arrives (§88)."""
import math
from random import Random

import pytest

from nca.evidence.explanations import OPEN, Explanations


class Chances:
    """An explanation of draws from a few outcomes: a fixed chance for each."""

    def __init__(self, *chances: float) -> None:
        self.chances = chances
        self.moved = 0

    def predict(self, action: object = None, dt: float = 1.0) -> None:
        self.moved += 1

    def correct(self, observation: object) -> float:
        if observation is None:
            return 0.0
        chance = self.chances[int(str(observation))]
        return math.log(chance) if chance > 0.0 else -math.inf


BROAD = math.log(1.0 / 3.0)


def draws(chances: tuple[float, ...], count: int, random: Random) -> list[int]:
    return random.choices(range(len(chances)), weights=chances, k=count)


@pytest.mark.parametrize("seed", range(10))
def test_the_mixture_is_never_far_behind_the_best(seed: int) -> None:
    """Proposition 88.1, by trial."""
    random = Random(seed)
    named = {index: Chances(*(lambda raw: [value / sum(raw) for value in raw])([random.random() for _ in range(3)]))
             for index in range(5)}
    beliefs = Explanations(named, open=BROAD, start=0.1)
    start = beliefs.weights()
    seen = draws(named[2].chances, 300, random)
    total = sum(beliefs.observe(draw) for draw in seen)
    for name, explanation in named.items():
        own = -sum(math.log(explanation.chances[draw]) for draw in seen)
        assert total <= own + math.log(1.0 / start[name]) + 1e-9
    assert sum(beliefs.weights().values()) == pytest.approx(1.0)
    assert beliefs.best() == 2


def test_a_missing_observation_moves_no_weight() -> None:
    beliefs = Explanations({"a": Chances(0.9, 0.05, 0.05), "b": Chances(0.1, 0.45, 0.45)}, open=BROAD)
    before = beliefs.weights()
    beliefs.predict()
    assert beliefs.observe(None) == 0.0 and beliefs.weights() == before and beliefs.observed == 0
    assert beliefs.named["a"].moved == 1  # type: ignore[attr-defined]


def test_the_open_explanation_grows_when_none_explains() -> None:
    beliefs = Explanations({"a": Chances(0.98, 0.01, 0.01)}, open=BROAD)
    for _ in range(10):
        beliefs.observe(0)
    assert not beliefs.wanted(0.5) and beliefs.best() == "a"
    for _ in range(10):
        beliefs.observe(2)
    assert beliefs.wanted(0.5) and beliefs.best() is OPEN
    assert [revision.after for revision in beliefs.revisions] == [OPEN]


def test_a_newcomer_is_scored_only_on_what_follows() -> None:
    """88.3: a rule made from what was seen gains nothing from it, and takes its weight from the open one."""
    beliefs = Explanations({"a": Chances(0.98, 0.01, 0.01)}, open=BROAD)
    for _ in range(30):
        beliefs.observe(2)
    open_before = beliefs.weight(OPEN)
    beliefs.propose("fitted", Chances(0.01, 0.01, 0.98), share=0.5)
    assert beliefs.weight("fitted") == pytest.approx(open_before / 2)
    assert beliefs.weight(OPEN) == pytest.approx(open_before / 2)
    for _ in range(5):
        beliefs.observe(2)
    assert beliefs.best() == "fitted"
    with pytest.raises(ValueError):
        beliefs.propose("fitted", Chances(1.0, 0.0, 0.0))


def test_sharing_keeps_an_explanation_revivable() -> None:
    """88.2 and 88.3: after a long run against it, a shared explanation is taken up within a few observations
    once the world is as it said; without sharing it is not."""
    def run(share: float) -> int:
        beliefs = Explanations({"a": Chances(0.8, 0.1, 0.1), "b": Chances(0.1, 0.1, 0.8)}, open=BROAD, share=share)
        for _ in range(400):
            beliefs.predict()
            beliefs.observe(2)
        for step in range(1, 200):
            beliefs.predict()
            beliefs.observe(0)
            if beliefs.best() == "a":
                return step
        return 200

    shared, plain = run(0.01), run(0.0)
    floor = 0.01 * (1 - 0.99) / 2
    assert shared <= math.ceil(math.log((1 - floor) / floor) / math.log(0.99 * 8)) + 2
    assert plain > 100


def test_room_drops_the_lightest_into_the_open_weight() -> None:
    beliefs = Explanations({"a": Chances(0.8, 0.1, 0.1), "b": Chances(0.1, 0.1, 0.8)}, open=BROAD, room=2)
    for _ in range(5):
        beliefs.observe(0)
    light, open_before = beliefs.weight("b"), beliefs.weight(OPEN)
    beliefs.propose("c", Chances(0.1, 0.8, 0.1), share=0.5)
    assert set(beliefs.named) == {"a", "c"}
    assert beliefs.weight("c") == pytest.approx((open_before + light) / 2)
    assert sum(beliefs.weights().values()) == pytest.approx(1.0)
    with pytest.raises(ValueError):
        beliefs.drop(OPEN)


def test_an_observation_nothing_allows_is_refused() -> None:
    beliefs = Explanations({"a": Chances(1.0, 0.0, 0.0)}, open=lambda observation: -math.inf)
    with pytest.raises(ValueError):
        beliefs.observe(1)


def test_a_prior_weighs_each_named_explanation_and_leaves_the_rest_open() -> None:
    beliefs = Explanations({"a": Chances(0.5, 0.25, 0.25), "b": Chances(0.25, 0.5, 0.25)}, open=BROAD,
                           prior={"a": 0.6, "b": 0.3})
    assert beliefs.weights() == pytest.approx({"a": 0.6, "b": 0.3, OPEN: 0.1})
    with pytest.raises(ValueError):
        Explanations({"a": Chances(1.0, 0.0, 0.0)}, open=BROAD, prior={"a": 1.0})


def test_log_weights_tell_apart_what_a_float_rounds_to_nought() -> None:
    class Fixed:
        def __init__(self, likely: float) -> None:
            self.likely = likely

        def predict(self, action: object = None, dt: float = 1.0) -> None: ...

        def correct(self, observation: object) -> float:
            return self.likely

    beliefs = Explanations({"good": Fixed(0.0), "bad": Fixed(-1000.0), "worse": Fixed(-2000.0)}, open=-1.0)
    beliefs.observe("anything")
    logs = beliefs.log_weights()
    assert list(logs) == [OPEN, "good", "bad", "worse"]
    assert beliefs.weight("bad") == beliefs.weight("worse") == 0.0
    assert logs["good"] - logs["bad"] == pytest.approx(1000.0) and logs["bad"] - logs["worse"] == pytest.approx(1000.0)
    assert {name: math.exp(value) for name, value in logs.items()} == beliefs.weights()
