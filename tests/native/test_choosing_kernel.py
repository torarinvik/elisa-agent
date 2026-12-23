"""The compiled functions of choosing and exploring against the same ones in Python."""
from __future__ import annotations

import random
from array import array
from collections.abc import Hashable
from functools import partial

import pytest
from reference import exploring as reference
from repeated import growth

from nca import native
from nca.exploring import Exploring, Offer, Practice, Weighing, Windows

kernel = native.load("choosing")
pytestmark = pytest.mark.skipif(kernel is None, reason="the choosing kernel is not built")
SEEDS = range(40)


def amounts(draw: random.Random, count: int) -> array[float]:
    return array("d", [draw.choice([0.0, 0.5, draw.gauss(0, 1)]) for _ in range(count)])


@pytest.mark.parametrize("seed", SEEDS)
def test_keys_give_the_same_chances(seed: int) -> None:
    draw = random.Random(seed)
    width, sharpness = draw.randint(1, 5), draw.choice([0.5, 14.0, 400.0])
    kept = [functions.open_keys(sharpness) for functions in (kernel, reference)]
    for _ in range(draw.randint(1, 12)):
        owner, key = draw.randrange(6), amounts(draw, width)
        for functions, keys in zip((kernel, reference), kept, strict=True):
            functions.add_key(keys, owner, key)
    experts = array("q", draw.sample([*range(8), -1], draw.randint(1, 9)))
    experts = array("q", [expert if expert < 6 else -1 for expert in experts])
    seen = amounts(draw, width)
    mine, theirs = (functions.chances(keys, experts, seen)
                    for functions, keys in zip((kernel, reference), kept, strict=True))
    assert mine == pytest.approx(theirs, rel=1e-9, abs=1e-12)
    with pytest.raises(kernel.ChoosingError):
        kernel.chances(kept[0], experts, amounts(draw, width + 1))


@pytest.mark.parametrize("seed", SEEDS)
def test_the_allowance_pays_for_the_same_actions(seed: int) -> None:
    draw = random.Random(seed)
    signals, terms = draw.randrange(4), (draw.choice([0.0, 0.1]), 1.0, 0.05, draw.choice([0.02, 0.5]), 0.5, 1.0)
    mine, theirs = kernel.open_allowance(*terms, signals), reference.open_allowance(*terms, signals)
    for _ in range(60):
        count = draw.randrange(6)
        rows = array("d", [number for _ in range(count) for number in (draw.choice([0.0, draw.gauss(0, 0.5)]),
                                                                       *(draw.random() for _ in range(4)))])
        said = array("d", [draw.uniform(-0.2, 1.2) for _ in range(count * signals)])
        speaking = tuple(partial(lambda signal, action: said[action * signals + signal], signal) for signal in range(signals))
        opportunities, limit = draw.choice([0.0, 2.0]), draw.random()
        found = kernel.propose(mine, list(range(count)), rows, speaking, opportunities, limit)
        assert found == reference.propose(theirs, rows, said, opportunities, limit)
        assert kernel.worthiest(rows, opportunities, limit) == reference.worthiest(rows, opportunities, limit)
        if found["place"] >= 0:
            payment = draw.gauss(0, 1)
            for functions, kept in ((kernel, mine), (reference, theirs)):
                functions.commit(kept, found["gap"])
                functions.pay_signals(kept, found["gap"], found["worth"], array("d", found["shares"]), payment)
        assert kernel.allowance_state(mine) == reference.allowance_state(theirs)
    with pytest.raises(kernel.ChoosingError):
        kernel.commit(mine, 2.0)


@pytest.mark.parametrize("seed", SEEDS)
def test_experts_wait_in_the_same_order(seed: int) -> None:
    draw = random.Random(seed)
    mine, theirs = kernel.open_line(), reference.open_line()
    for _ in range(100):
        count = draw.randrange(5)
        names = array("q", [draw.randrange(12) for _ in range(count)])
        chances = array("d", [draw.choice([0.1, 0.5, draw.random()]) for _ in range(count)])
        costs = array("d", [draw.choice([0.0, 1.0, 2.0]) for _ in range(count)])
        assert kernel.ranked(chances, costs) == reference.ranked(chances, costs)
        offers = draw.random(), draw.randrange(2), names, chances, costs, draw.random() < 0.3 and count > 0
        assert kernel.lead(mine, *offers) == reference.lead(theirs, *offers)
        for _ in range(draw.randrange(4)):
            [turn] = kernel.next_turn(mine)
            assert (turn,) == reference.next_turn(theirs)
            if turn["check"]:
                assert kernel.take_turn(mine, turn["branch"]) == reference.take_turn(theirs, turn["branch"])
    kernel.clear_line(mine)
    assert kernel.next_turn(mine)[0]["branch"] == -1


@pytest.mark.parametrize("seed", SEEDS)
def test_scores_move_alike(seed: int) -> None:
    draw = random.Random(seed)
    width = draw.randint(1, 5)
    mine, theirs = kernel.open_scores(width), reference.open_scores(width)
    for _ in range(80):
        thing, score = draw.randrange(4), draw.choice([1e16, -1.0, 1e-9, draw.random()])
        kernel.note_score(mine, thing, score)
        reference.note_score(theirs, thing, score)
        assert kernel.progress(mine, thing) == reference.progress(theirs, thing)


def refused(source: random.Random) -> Offer:
    return Offer(source.randrange(9), *(source.choice([0.0, source.random()]) for _ in range(5)))


def test_offers_are_weighed_and_explored_as_their_terms_say() -> None:
    for seed in range(500):
        draw = random.Random(seed)
        offers, limit = [refused(draw) for _ in range(draw.randrange(7))], draw.random()
        weighing, asked = Weighing(draw.choice([0.0, 3.0]), limit), []  # type: ignore[var-annotated]
        permitted = [offer for offer in offers if offer.risk <= limit]
        assert weighing.permitted(iter(offers)) == permitted
        rows = array("d", [term for offer in offers for term in (offer.usefulness, offer.knowledge, offer.cost, offer.risk, offer.harm)])
        place = reference.worthiest(rows, weighing.opportunities, limit)
        assert weighing.choose(iter(offers)) is (None if place < 0 else offers[place])

        def signal(kind: int, name: Hashable, asked: list[object] = asked) -> float:
            asked.append((name, kind))
            return random.Random(f"{kind}{name}").uniform(-.2, 1.2)
        signals = {str(kind): partial(signal, kind) for kind in range(draw.randrange(3))}
        exploring, theirs = Exploring(weighing, signals, rate=.1, cap=1.0, start=.5), reference.open_allowance(.1, 1.0, .05, .02, .5, 1.0, len(signals))
        for _ in range(3):
            taken = exploring.propose(iter(offers))
            assert asked == [(offer.name, kind) for offer in permitted for kind in range(len(signals))]
            said = array("d", [signal(kind, offer.name, []) for offer in offers for kind in range(len(signals))])
            found = reference.propose(theirs, rows, said, weighing.opportunities, limit)
            assert (taken is None) == (found["place"] < 0)
            if taken is not None:
                assert taken.offer is offers[found["place"]] and [taken.worth, taken.gap, *taken.shares.values()] == [
                    found["worth"], found["gap"], *found["shares"]]
                exploring.commit(taken)
                exploring.paid(taken, .7)
                reference.commit(theirs, found["gap"])
                reference.pay_signals(theirs, found["gap"], found["worth"], array("d", found["shares"]), .7)
                assert [exploring.allowance, exploring.given_up, *exploring.trust.values()] == reference.allowance_state(theirs)
            asked.clear()


class Speeds:
    """Windows that are asked for each thing."""

    def __init__(self, width: int) -> None:
        self.windows = Windows(width)

    def note(self, item: Hashable, score: float) -> None:
        self.windows.note(item, score)

    def of(self, item: Hashable) -> float | None:
        speed = self.windows.of(item)
        return None if speed is None else -speed


def test_things_are_practised_as_the_reference_has_them() -> None:
    for seed in range(300):
        draw = random.Random(seed)
        width, back, things = draw.randint(1, 3), draw.randint(1, 5), ["a", 1, ("b", 2), None, 2.5]
        costs = {item: draw.uniform(.1, 2.0) for item in things if draw.random() < .5}
        ours = [Practice(progress, back=back, costs=costs) for progress in (Windows(width), Speeds(width))]
        turns, scores = reference.open_practice(), reference.open_scores(width)
        for _ in range(50):
            items = draw.sample(things, draw.randint(1, 5))
            numbers = [things.index(item) for item in items]
            if reference.begin_turn(turns, back):
                place = reference.neglected(turns, numbers)
            else:
                place = reference.fastest([reference.progress(scores, number) for number in numbers], [costs.get(item, 1.0) for item in items])
            reference.practised(turns, numbers[place])
            score = draw.choice([0.0, 1.0, draw.random()])
            for practice in ours:
                assert practice.next(items) == items[place]
                practice.note(items[place], score)
            reference.note_score(scores, numbers[place], score)
        assert [practice.turn for practice in ours] == [50, 50]


def test_what_a_caller_raises_ends_the_choice() -> None:
    def failing(_: Hashable) -> float:
        raise LookupError("not known")
    exploring = Exploring(Weighing(), {"doubt": failing}, rate=.1, cap=1.0)
    with pytest.raises(LookupError, match="not known"):
        exploring.propose([Offer("one")])
    for wrong in ("one", None):
        with pytest.raises(TypeError):
            Exploring(Weighing(), {"doubt": lambda _, wrong=wrong: wrong}, rate=.1, cap=1.0).propose([Offer("one")])
    with pytest.raises(AttributeError):
        Weighing().choose([object()])  # type: ignore[list-item]

    class Broken(Windows):
        def of(self, item: Hashable) -> float | None:
            return failing(item)
    practice = Practice(Broken())
    with pytest.raises(LookupError):
        practice.next(["one"])
    with pytest.raises(TypeError):
        practice.next([[]])  # type: ignore[list-item]
    with pytest.raises(ValueError, match="nothing"):
        practice.next([])


def test_choosing_keeps_no_memory() -> None:
    prepare = """
from nca.exploring import Exploring, Offer, Practice, Weighing
offers = [Offer(str(place), place * .5) for place in range(20)]
exploring, practice = Exploring(Weighing(), {"doubt": len, "other": hash}, rate=.1, cap=1.0), Practice()
def once():
    exploring.choose(offers)
    Weighing().choose(offers)
    practice.note(practice.next(offers), 1.0)
"""
    assert growth(prepare, "once()", 1000, 30000) < .05
