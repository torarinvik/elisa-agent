"""The native learner against the theory written out in Python: the same votes, choices, views, joins and likenesses
after every judgement."""

import pickle
from collections.abc import Hashable
from itertools import permutations
from random import Random
from typing import Any

import numpy as np
import pytest
from learner_references import ReferenceInquiry

from nca.learning.inquiry import Inquiry

Situation = tuple[Hashable, ...]
OPTIONS = ("sheds", "alike", "steady", "pairs", "coarsest", "odds", "shortlist", "limit", "keep")
LARGE = (1 << 63) - 1


def read(situation: Situation, probe: int) -> Hashable:
    return situation[probe]


def options(rng: Random, named: tuple[str, ...], probes: int) -> dict[str, Any]:
    """Random settings, of which only those named depart from the plain learner's. Costs at these prices are sums
    without rounding, so that equal ones are equal in whatever order they are added."""
    turned = [(*rng.choice(list(permutations(range(min(probes, 4))))), *range(4, probes)) for _ in range(rng.randrange(1, 4))]
    chosen: dict[str, Any] = {name: True for name in named if name not in ("shortlist", "limit", "keep")}
    chosen |= {"shortlist": rng.choice([1, 2, 3])} if "shortlist" in named else {}
    chosen |= {"limit": rng.choice([0, 1, 2])} if "limit" in named else {}
    chosen |= {"keep": rng.choice([0.3, 0.9])} if "keep" in named else {}
    return chosen | {"largest": rng.choice([1, 2, 3]), "price": rng.choice([0.0, 0.25, 0.5, 1.0, 2.0]),
                     "turns": turned if {"sheds", "alike", "steady"} & set(named) or rng.random() < 0.3 else []}


def compared(seed: int, named: tuple[str, ...], steps: int = 45) -> None:
    rng = Random(seed)
    probes, values = rng.choice([1, 3, 4, 5]), rng.choice([1, 2, 3, 4])
    settings = options(rng, named, probes)
    learner = Inquiry(range(probes), read, **settings)
    reference = ReferenceInquiry(range(probes), read, **settings)
    alphabet = [None, "x", (1, 2), 3.5][:values]
    relevant = [(rng.randrange(probes), rng.randrange(probes)) for _ in range(3)]
    guesses, others = Random(seed), Random(seed)
    for step in range(steps):
        offers = [(tuple(rng.choice(alphabet) for _ in range(probes)), rng.randrange(3)) for _ in range(rng.randrange(1, 4))]
        taken = learner.choose(offers, guesses)
        assert taken == reference.choose(offers, others)
        situation, action = offers[taken]
        assert learner.votes(situation, action) == reference.votes(situation, action)
        assert learner.observe(situation, action) == reference.observe(situation, action)
        first, second = relevant[action]
        good = (situation[first] == situation[second] or situation[first] is None) != (rng.random() < 0.05)
        learner.judge(situation, action, good)
        reference.judge(situation, action, good)
        assert (learner.view, learner.frames, learner.same, learner.pivot) == (
            reference.view, reference.frames, reference.same, reference.pivot)
        if step == steps // 2:
            learner = pickle.loads(pickle.dumps(learner))
    assert learner.cases == reference.cases


@pytest.mark.parametrize("option", [None, *OPTIONS])
@pytest.mark.parametrize("seed", range(8))
def test_each_option_alone_learns_as_the_reference(option: str | None, seed: int) -> None:
    compared(seed, () if option is None else (option,))


@pytest.mark.parametrize("seed", range(100, 160))
def test_options_together_learn_as_the_reference(seed: int) -> None:
    rng = Random(seed)
    compared(seed, tuple(name for name in OPTIONS if rng.random() < 0.5))


@pytest.mark.parametrize("seed", range(6))
def test_a_long_run_looks_again_whenever_a_probe_may_have_come_to_pay(seed: int) -> None:
    """The view is counted anew only when a further probe could have become worth taking up."""
    rng = Random(seed)
    settings: dict[str, Any] = {"largest": rng.choice([1, 2]), "price": rng.choice([0.25, 1.0, 2.0]), "keep": 0.5}
    learner, reference = Inquiry(range(5), read, **settings), ReferenceInquiry(range(5), read, **settings)
    for step in range(260):
        situation = tuple(rng.randrange(3) for _ in range(5))
        good = (situation[1] + situation[3]) % 2 == 0 if step > 120 else situation[0] == 0
        learner.judge(situation, step % 2, good)
        reference.judge(situation, step % 2, good)
        assert learner.view == reference.view


@pytest.mark.parametrize("largest", [1, 2])
def test_codes_of_any_size_are_told_apart(largest: int) -> None:
    """Readings at the end of the signed 64-bit range cost no more room than small ones."""
    rng, high = Random(3), [0, 1, LARGE - 1, LARGE]
    learner = Inquiry(range(3), read, largest=largest, coded=True, turns=[(1, 0, 2)], alike=True)
    small = Inquiry(range(3), read, largest=largest, coded=True, turns=[(1, 0, 2)], alike=True)
    for _ in range(80):
        row = tuple(rng.randrange(4) for _ in range(3))
        situation = tuple(high[code] for code in row)
        assert learner.votes(situation, "a") == small.votes(row, "a")
        learner.judge(situation, "a", row[0] == row[1])
        small.judge(row, "a", row[0] == row[1])
    assert learner.view == small.view and learner.same == small.same
    assert learner.cases[-1][0] == tuple(high[code] for code in small.cases[-1][0])


@pytest.mark.parametrize("seed", range(6))
def test_costs_count_the_minority_of_each_class_and_its_price(seed: int) -> None:
    rng = Random(seed)
    learner = Inquiry(range(4), read, largest=2, price=0.5)
    judged = [(tuple(rng.randrange(3) for _ in range(4)), rng.choice("ab"), rng.random() < 0.5) for _ in range(40)]
    learner.judge_many(judged)
    subsets = [(), (0,), (1, 3), (-1, 1), (2, 2)]
    for action in "abc":
        expected = []
        for subset in subsets:
            classes: dict[Situation, list[int]] = {}
            for situation, judged_action, good in judged:
                if judged_action == action:
                    classes.setdefault(tuple(situation[index] for index in subset), [0, 0])[good] += 1
            expected.append(sum(min(counts) + 0.5 for counts in classes.values()))
        np.testing.assert_array_equal(learner.costs(subsets, action), expected)
        assert [learner.cost(subset, action) for subset in subsets] == expected
    with pytest.raises(IndexError):
        learner.costs([(4,)], "a")


@pytest.mark.parametrize("together", [0, 1, 2, 9])
def test_unmet_counts_sets_never_read_where_the_action_was_good(together: int) -> None:
    rng = Random(together)
    learner = Inquiry(range(3), read, largest=1)
    met: dict[str, set[Hashable]] = {"a": set(), "b": set()}
    sets = [subset for size in range(1, min(together, 3) + 1) for subset in permutations(range(3), size) if list(subset) == sorted(subset)]
    for _ in range(30):
        situation, action, good = tuple(rng.randrange(4) for _ in range(3)), rng.choice("ab"), rng.random() < 0.5
        for asked in "ab":
            assert learner.unmet(situation, asked, together) == sum(
                (subset, tuple(situation[index] for index in subset)) not in met[asked] for subset in sets)
        learner.judge(situation, action, good)
        if good:
            met[action] |= {(subset, tuple(situation[index] for index in subset)) for subset in sets}
    assert learner.unmet(("new", 0, 0), "never judged", together) == len(sets)


def test_a_damaged_learner_is_refused() -> None:
    learner = Inquiry(range(3), read, largest=2, turns=[(1, 0, 2)])
    for index in range(20):
        learner.judge((index % 2, index % 3, index % 5), index % 2, index % 3 == 0)
    state = learner.__getstate__()
    image = state["learner"]
    for damaged in (b"", image[:-1], image + b"\0", image[:40] + bytes([image[40] ^ 1]) + image[41:]):
        with pytest.raises(ValueError, match="damaged"):
            Inquiry.__new__(Inquiry).__setstate__(state | {"learner": damaged})
