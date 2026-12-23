"""The compiled functions of choosing and exploring against the same ones in Python."""
from __future__ import annotations

import random
from array import array

import pytest

from nca import native
from nca.exploring import reference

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
        opportunities, limit = draw.choice([0.0, 2.0]), draw.random()
        found = kernel.propose(mine, rows, said, opportunities, limit)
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
