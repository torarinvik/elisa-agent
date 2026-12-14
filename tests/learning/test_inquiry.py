import os
import pickle
from collections.abc import Hashable, Sequence
from itertools import combinations
from pathlib import Path
from random import Random

import numpy as np
import pytest

from nca import native
from nca.learning.inquiry import Inquiry, World

Situation = tuple[int, ...]


def read(situation: Situation, probe: int) -> int:
    return situation[probe]


def taught(inquiry: Inquiry, acceptable: object, *, rounds: int, seed: int = 7, width: int = 12) -> int:
    """Teach a choice among six random candidates and return the takeovers."""
    rng, takeovers = Random(seed), 0
    for _ in range(rounds):
        candidates = [tuple(rng.randrange(2) for _ in range(width)) for _ in range(6)]
        good = [candidate for candidate in candidates if acceptable(candidate)]
        chosen = candidates[inquiry.choose([(candidate, "take") for candidate in candidates], rng)]
        if good and not acceptable(chosen):
            takeovers += 1
            inquiry.judge(chosen, "take", False)
            inquiry.judge(good[0], "take", True)
    return takeovers


def test_an_empty_view_grows_to_the_probes_the_target_depends_on() -> None:
    inquiry = Inquiry(range(12), read, largest=2)
    assert inquiry.looking_at == ()
    early = taught(inquiry, lambda seen: seen[2] == 1 and seen[9] == 0, rounds=300)
    late = taught(inquiry, lambda seen: seen[2] == 1 and seen[9] == 0, rounds=300, seed=8)
    assert {2, 9} <= set(inquiry.looking_at) and len(inquiry.view) <= 4
    assert late == 0 and early <= 30
    assert inquiry.looked < 12 * 6 * 600 / 2 and inquiry.studied == 12 * inquiry.judgements


def test_the_price_of_a_class_keeps_probes_from_being_bought_to_split_classes() -> None:
    """Verdicts no probe explains: a free class buys probes for them, a priced one does not."""
    rng = Random(3)
    cases = [(tuple(rng.randrange(4) for _ in range(12)), rng.random() < 0.5) for _ in range(60)]
    free, priced = Inquiry(range(12), read, largest=2, price=0.0), Inquiry(range(12), read, largest=2)
    for situation, good in cases:
        free.judge(situation, "take", good)
        priced.judge(situation, "take", good)
    assert len(free.view) >= 4 and len(priced.view) <= 1


def test_each_action_is_explained_by_its_own_probes_and_a_saved_learner_is_made_again() -> None:
    rng, inquiry = Random(1), Inquiry(range(10), read, largest=1)
    depends = {"a": 3, "b": 7, "c": 1}
    for _ in range(150):
        situation, action = tuple(rng.randrange(3) for _ in range(10)), rng.choice("abc")
        inquiry.judge(situation, action, situation[depends[action]] == 1)
    assert sorted(inquiry.looking_at) == [1, 3, 7]
    restored = pickle.loads(pickle.dumps(inquiry))
    for action, probe in depends.items():
        situation = tuple(1 if index == probe else 0 for index in range(10))
        good, bad = restored.votes(situation, action)
        assert good > bad and restored.votes(situation, action) == inquiry.votes(situation, action)


def test_actions_that_are_one_action_turned_are_joined_and_taught_together() -> None:
    """Action ``i`` of four is good where probe ``i`` is set; a turn moves each probe one place round the four."""
    cycle = tuple((index + 1) % 4 if index < 4 else index for index in range(8))
    twice = tuple(cycle[place] for place in cycle)
    thrice = tuple(cycle[place] for place in twice)
    rng, joined, apart = Random(2), Inquiry(range(8), read, largest=1, turns=(cycle, twice, thrice)), None
    apart = Inquiry(range(8), read, largest=1)
    for _ in range(60):
        situation, action = tuple(rng.randrange(2) for _ in range(8)), rng.randrange(4)
        for inquiry in (joined, apart):
            inquiry.judge(situation, action, situation[action] == 1)
    assert {joined.frame(action)[0] for action in range(4)} == {joined.cases[0][1]}
    assert all(action in joined.looking_for(action) for action in range(4))
    assert len(joined.view) <= 2 and len(apart.view) == 4
    lean = Inquiry(range(8), read, largest=1, turns=(cycle, twice, thrice), sheds=True)
    for readings, action, good in joined.cases:
        lean.judge(readings, action, good)
    assert len(lean.view) == 1 and all(lean.looking_for(action) == (action,) for action in range(4))
    fresh = Inquiry(range(8), read, largest=1, turns=(cycle, twice, thrice))
    for _ in range(12):
        situation = tuple(rng.randrange(2) for _ in range(8))
        for action in (0, 1):
            fresh.judge(situation, action, situation[action] == 1)
    fresh.judge((0, 0, 1, 0, 0, 0, 0, 0), 2, True)
    fresh.judge((0, 0, 0, 0, 0, 0, 0, 0), 2, False)
    fresh.judge((1, 1, 0, 0, 1, 1, 1, 1), 2, False)
    good, bad = fresh.votes((0, 0, 1, 0, 1, 0, 1, 0), 2)
    assert good > bad


def test_actions_with_unlike_targets_stay_apart() -> None:
    cycle = tuple((index + 1) % 4 if index < 4 else index for index in range(8))
    rng, inquiry = Random(3), Inquiry(range(8), read, largest=1, turns=(cycle,))
    for _ in range(80):
        situation, action = tuple(rng.randrange(2) for _ in range(8)), rng.randrange(2)
        inquiry.judge(situation, action, situation[0] == 1 if action == 0 else situation[5] == 0)
    assert inquiry.frame(0)[0] != inquiry.frame(1)[0]
    with pytest.raises(ValueError, match="turn"):
        Inquiry(range(3), read, largest=1, turns=((0, 0, 1),))


def test_a_shortlist_finds_the_same_probes_in_a_large_pool() -> None:
    whole, short = Inquiry(range(12), read, largest=3), Inquiry(range(12), read, largest=3, shortlist=4)
    for inquiry in (whole, short):
        taught(inquiry, lambda seen: seen[2] == 1 and seen[9] == 0, rounds=300)
    assert {2, 9} <= set(short.looking_at) and len(short.view) <= len(whole.view) + 2
    with pytest.raises(ValueError, match="shortlist"):
        Inquiry(range(3), read, largest=2, shortlist=0)


def test_the_view_keeps_within_its_limit_and_malformed_pools_are_refused() -> None:
    inquiry = Inquiry(range(12), read, largest=2, limit=1)
    taught(inquiry, lambda seen: seen[2] == 1 and seen[9] == 0, rounds=100)
    assert len(inquiry.view) == 1
    with pytest.raises(ValueError, match="distinct"):
        Inquiry((0, 0), read, largest=1)
    with pytest.raises(ValueError, match="non-negative"):
        Inquiry((0, 1), read, largest=1, price=-1.0)


SWAPPED = ((1, 0, 3, 2, 5, 4),)


def chosen(inquiry: Inquiry, acceptable: object, *, rounds: int, seed: int) -> int:
    """Teach a choice among six candidates of six readings in four values and return the takeovers."""
    rng, takeovers = Random(seed), 0
    for _ in range(rounds):
        candidates = [tuple(rng.randrange(4) for _ in range(6)) for _ in range(6)]
        good = [candidate for candidate in candidates if acceptable(candidate)]
        taken = candidates[inquiry.choose([(candidate, "take") for candidate in candidates], rng)]
        if good and not acceptable(taken):
            takeovers += 1
            inquiry.judge(taken, "take", False)
            inquiry.judge(good[0], "take", True)
    return takeovers


def test_situations_alike_under_a_turn_share_their_judgements() -> None:
    """The target reads probes 0 and 1 in either order: the turn that swaps them leaves every verdict as it was."""

    def acceptable(seen: Situation) -> bool:
        return {seen[0], seen[1]} in ({0, 2}, {1, 3})

    apart = Inquiry(range(6), read, largest=2, keep=0.3, turns=SWAPPED)
    alike = Inquiry(range(6), read, largest=2, keep=0.3, turns=SWAPPED, alike=True)
    early = [chosen(inquiry, acceptable, rounds=300, seed=7) for inquiry in (apart, alike)]
    assert alike.same == {"take": (1,)} and alike.pivot["take"] in (0, 1) and apart.same == {}
    assert 3 * early[1] <= 2 * early[0]
    assert chosen(alike, acceptable, rounds=300, seed=17) == 0
    assert alike.observe((2, 0, 1, 1, 1, 1), "take") == alike.observe((0, 2, 1, 1, 1, 1), "take")
    restored = pickle.loads(pickle.dumps(alike))
    assert (restored.same, restored.pivot) == (alike.same, alike.pivot)
    assert restored.votes((2, 0, 1, 1, 1, 1), "take") == alike.votes((2, 0, 1, 1, 1, 1), "take")


def test_a_turn_that_changes_the_verdict_is_not_taken_for_a_likeness() -> None:
    def acceptable(seen: Situation) -> bool:
        return seen[0] == 0 and seen[1] != 0

    inquiry = Inquiry(range(6), read, largest=2, keep=0.3, turns=SWAPPED, alike=True)
    chosen(inquiry, acceptable, rounds=300, seed=7)
    assert inquiry.same == {} and chosen(inquiry, acceptable, rounds=300, seed=17) == 0


def test_each_shared_action_has_its_own_likenesses() -> None:
    """Action ``a`` reads probes 0 and 1 in either order; action ``b`` reads probe 0 alone, and against ``a``."""
    inquiry, rng = Inquiry(range(6), read, largest=2, keep=0.3, turns=SWAPPED, alike=True), Random(3)
    for _ in range(150):
        seen = tuple(rng.randrange(4) for _ in range(6))
        inquiry.judge(seen, "a", seen[0] == 0 or seen[1] == 0)
        inquiry.judge(seen, "b", seen[0] != 0)
    assert inquiry.frame("b")[0] == "b" and inquiry.same == {"a": (1,)}
    assert inquiry.observe((2, 0, 1, 1, 1, 1), "a") == inquiry.observe((0, 2, 1, 1, 1, 1), "a")
    assert inquiry.votes((3, 0, 1, 1, 1, 1), "b")[0] > inquiry.votes((0, 3, 1, 1, 1, 1), "b")[0]


def test_steady_joins_change_less_under_a_teacher_who_contradicts_themselves() -> None:
    """Four actions that are one turned, one judgement in five reversed: the joins are counted as they change."""
    cycle = tuple((index + 1) % 4 if index < 4 else index for index in range(8))
    twice = tuple(cycle[place] for place in cycle)
    turns = (cycle, twice, tuple(cycle[place] for place in twice))
    changes = []
    for steady in (False, True):
        rng, inquiry = Random(3), Inquiry(range(8), read, largest=1, keep=0.3, turns=turns, steady=steady)
        held, count = dict(inquiry.frames), 0
        for _ in range(200):
            situation, action = tuple(rng.randrange(2) for _ in range(8)), rng.randrange(4)
            inquiry.judge(situation, action, (situation[action] == 1) != (rng.random() < 0.2))
            count, held = count + (inquiry.frames != held), dict(inquiry.frames)
        changes.append(count)
        assert len({inquiry.frame(action)[0] for action in range(4)}) == 1
    assert 2 * changes[1] <= changes[0]


def test_a_target_bad_only_where_two_probes_meet_is_taken_up_with_two_together() -> None:
    """Bad where both of two probes read true, which is rare; neither alone lowers the cost (THEORY 54.13)."""
    def taught(pairs: bool) -> Inquiry:
        rng, learner = Random(3), Inquiry(tuple(range(6)), lambda seen, probe: seen[probe], largest=2, pairs=pairs)
        for _ in range(400):
            seen = tuple(rng.random() < 0.2 for _ in range(6))
            learner.judge(seen, "take", not (seen[1] and seen[4]))
        return learner

    assert not {1, 4} <= set(taught(False).looking_at)
    learner = taught(True)
    assert set(learner.looking_at) == {1, 4}
    for seen, good in (((True, True, False, False, True, False), False), ((True, True, True, True, False, True), True)):
        votes = learner.votes(seen, "take")
        assert (votes[0] > votes[1]) == good


def test_among_probes_that_lower_the_cost_alike_the_one_that_reads_the_fewest_values_is_taken_up() -> None:
    """Judgements a value explains with three classes and a sameness with two and one wrong (THEORY 54.15)."""
    def taught(coarsest: bool) -> Inquiry:
        learner = Inquiry(("value", "same"), lambda seen, probe: seen[probe], largest=1, limit=1, coarsest=coarsest)
        for value, same, good in ((1, True, True), (1, True, True), (1, True, True), (2, True, False),
                                  (3, False, False), (3, False, False)):
            learner.judge({"value": value, "same": same}, "take", good)
        return learner

    assert taught(False).looking_at == ("value",) and taught(True).looking_at == ("same",)


def _reference_costs(codes: np.ndarray, actions: np.ndarray, good: np.ndarray, largest: int, view: Sequence[int],
                     price: float) -> tuple[float, np.ndarray]:
    """The counting ``Inquiry._costs`` did in NumPy before it was native, kept as the reference."""
    values, probes, kinds = int(codes.max()) + 1, codes.shape[1], int(actions.max()) + 1
    least, offers = np.full(kinds, np.inf), np.full((probes, kinds), np.inf)
    for size in range(min(largest, len(view) + 1)):
        for subset in combinations(view, size):
            _, classes = np.unique(codes[:, subset], axis=0, return_inverse=True)
            classes = classes.reshape(-1) * kinds + actions
            span = (int(classes.max()) // kinds + 1) * kinds
            if not size:
                counts = [np.bincount(actions[verdict], minlength=kinds) for verdict in (good, ~good)]
                least = np.minimum(*counts) + price * (counts[0] + counts[1] > 0)
            keys = classes[:, None] + span * codes + np.arange(probes) * (span * values)
            counts = [np.bincount(keys[verdict].ravel(), minlength=probes * span * values)
                      .reshape(probes, values, span // kinds, kinds) for verdict in (good, ~good)]
            offers = np.minimum(offers, np.minimum(*counts).sum(axis=(1, 2))
                                + price * np.count_nonzero(counts[0] + counts[1], axis=(1, 2)))
    least = np.minimum(least, offers[list(view)].min(axis=0, initial=np.inf))
    return float(least.sum()), np.minimum(offers, least).sum(axis=1)


@pytest.mark.parametrize("seed", range(12))
def test_native_probe_costs_match_the_reference(seed: int) -> None:
    generator = np.random.default_rng(seed)
    rows, probes = int(generator.integers(1, 40)), int(generator.integers(1, 9))
    codes = generator.integers(0, int(generator.integers(1, 5)), size=(rows, probes))
    actions = generator.integers(0, int(generator.integers(1, 4)), size=rows)
    good = generator.random(rows) < 0.5
    view = [int(probe) for probe in generator.permutation(probes)[:int(generator.integers(0, min(probes, 4) + 1))]]
    largest, price = int(generator.integers(1, 4)), float(generator.choice([0.0, 0.5, 1.0]))
    inquiry = Inquiry(range(probes), read, largest=largest, price=price)
    inquiry.view = view
    least, offers = inquiry._costs(codes, actions, good, largest)
    expected_least, expected_offers = _reference_costs(codes, actions, good, largest, view, price)
    assert least == expected_least
    np.testing.assert_array_equal(offers, expected_offers)


@pytest.mark.parametrize("seed", range(8))
def test_single_probe_cost_matches_the_reference(seed: int) -> None:
    generator = np.random.default_rng(seed)
    codes = generator.integers(0, 4, size=(int(generator.integers(1, 30)), 6))
    good = generator.random(len(codes)) < 0.5
    inquiry = Inquiry(range(6), read, largest=2, price=float(generator.choice([0.0, 1.0])))
    expected = min(float(_reference_ranked(codes, good, inquiry.price).min()), min(good.sum(), (~good).sum()) + inquiry.price)
    assert inquiry._single(codes, good) == expected


def _reference_imaged(codes: np.ndarray, turns: np.ndarray, order: np.ndarray) -> np.ndarray:
    """The NumPy choice of each row's first image, kept as the reference."""
    seen = codes[:, order]
    first = np.ones(seen.shape[:2], dtype=bool)
    for column in range(seen.shape[2]):
        values = np.where(first, seen[:, :, column], np.iinfo(seen.dtype).max)
        first &= values == values.min(axis=1, keepdims=True)
    return np.take_along_axis(codes, turns[first.argmax(axis=1)], axis=1)


@pytest.mark.parametrize("seed", range(8))
def test_first_images_match_the_reference(seed: int) -> None:
    generator = np.random.default_rng(seed)
    probes = 5
    turns = [tuple(range(probes)), *(tuple(int(p) for p in generator.permutation(probes)) for _ in range(3))]
    inquiry = Inquiry(range(probes), read, largest=2, turns=turns)
    inquiry.view = [int(p) for p in generator.permutation(probes)[:int(generator.integers(0, 4))]]
    codes = generator.integers(0, 3, size=(int(generator.integers(1, 30)), probes))
    same, pivot = (1, 2, 3), (None if seed % 2 else int(generator.integers(0, probes)))
    chosen = np.array(turns)[[0, *same]]
    order = np.hstack((chosen[:, [] if pivot is None else chosen[:, pivot]], chosen[:, inquiry.view])).astype(int)
    np.testing.assert_array_equal(inquiry._imaged(codes, same, pivot), _reference_imaged(codes, chosen, order))


def _reference_growth(learner: Inquiry) -> list[int]:
    """The view ``_grow`` reaches by its Python loop, pairs and coarsest choice included, from the learner's view."""
    view = list(learner.view)
    codes, actions, good = learner._shared()
    while True:
        current, offers = learner._costs(codes, actions, good, learner.largest, view)
        offers[view] = np.inf
        best = int(offers.argmin())
        if learner.coarsest and offers[best] < current:
            best = min(np.flatnonzero(offers <= offers[best] + 1e-9).tolist(), key=lambda index: len(np.unique(codes[:, index])))
        if learner.limit is not None and len(view) >= learner.limit:
            break
        if offers[best] < current:
            view.append(best)
            continue
        found, least = None, current
        for first in range(len(learner.probes)) if learner.pairs else ():
            if first not in view:
                widened = learner._costs(codes, actions, good, learner.largest, [*view, first])[1]
                widened[[*view, first]] = np.inf
                if widened.min() < least:
                    least, found = float(widened.min()), (first, int(widened.argmin()))
        if found is None:
            break
        view.extend(found)
    return view


@pytest.mark.parametrize("seed", range(12))
def test_native_view_growth_matches_the_python_loop(seed: int) -> None:
    drawn = Random(seed)
    probes, largest = drawn.randint(3, 9), drawn.randint(1, 3)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=largest,
                      price=drawn.choice([0.0, 0.5, 1.0]), limit=drawn.choice([None, 1, 2]))
    target = drawn.sample(range(probes), 2)
    for _ in range(drawn.randint(5, 80)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        learner.cases.append((situation, situation[0] % 2, situation[target[0]] == situation[target[1]]))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    learner.view = drawn.sample(range(probes), drawn.randint(0, 1))
    held, expected = len(learner.view), _reference_growth(learner)
    assert learner._grow() == (len(expected) > held)
    assert learner.view == expected


@pytest.mark.parametrize("seed", range(40))
def test_native_growth_takes_pairs_and_the_coarsest_probe_as_the_python_loop(seed: int) -> None:
    """Probes that matter only together are taken up as a pair, and ties go to the probe reading fewest values."""
    drawn = Random(seed)
    probes = drawn.randint(3, 8)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=drawn.choice([1, 1, 2, 3]),
                      price=drawn.choice([0.0, 0.5, 1.0]), limit=drawn.choice([None, None, 1, 3]),
                      pairs=drawn.random() < 0.8, coarsest=drawn.random() < 0.5)
    target = drawn.sample(range(probes), 2)
    for _ in range(drawn.randint(20, 70)):
        situation = tuple(drawn.randrange(drawn.choice([2, 4])) for _ in range(probes))
        learner.cases.append((situation, 0, (situation[target[0]] + situation[target[1]]) % 2 == 0))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    learner.view = drawn.sample(range(probes), drawn.randint(0, 1))
    held, expected = len(learner.view), _reference_growth(learner)
    assert learner._grow() == (len(expected) > held)
    assert learner.view == expected


@pytest.mark.parametrize("seed", range(10))
def test_judging_many_at_once_learns_as_judging_each(seed: int) -> None:
    drawn = Random(seed)
    probes, largest = drawn.randint(3, 9), drawn.randint(1, 3)
    settings = {"largest": largest, "price": drawn.choice([0.5, 1.0]), "limit": drawn.choice([None, 2]),
                "keep": drawn.choice([0.0, 0.5])}
    target = drawn.sample(range(probes), 2)
    stream = [(situation, situation[0] % 3, situation[target[0]] == situation[target[1]])
              for situation in (tuple(drawn.randrange(3) for _ in range(probes)) for _ in range(drawn.randint(5, 90)))]
    one, many = (Inquiry(range(probes), lambda situation, probe: situation[probe], **settings) for _ in range(2))
    for case in stream:
        one.judge(*case)
    cut = drawn.randrange(len(stream))
    many.judge_many(stream[:cut])
    many.judge_many(stream[cut:])
    assert many.view == one.view and many.cases == one.cases and many.studied == one.studied
    queries = [(tuple(drawn.randrange(3) for _ in range(probes)), action) for action in range(3) for _ in range(5)]
    assert [many.votes(*query) for query in queries] == [one.votes(*query) for query in queries]


@pytest.mark.parametrize(("seed", "turned"), [(seed, seed % 2 == 1) for seed in range(8)])
def test_a_coded_learner_given_rows_learns_as_one_reading_each(seed: int, turned: bool) -> None:
    drawn = Random(seed)
    probes = 6
    rows = np.array([[drawn.randrange(4) for _ in range(probes)] for _ in range(drawn.randint(5, 70))], dtype=np.int64)
    actions = [int(row[0]) % 2 for row in rows]
    good = [bool(row[1] == row[3]) for row in rows]
    turns = [[1, 0, 2, 3, 4, 5]] if turned else []
    settings = {"largest": 2, "turns": turns, "alike": turned}
    reading, coded = (Inquiry(range(probes), lambda situation, probe: situation[probe], **settings),
                      Inquiry(range(probes), lambda situation, probe: situation[probe], coded=True, **settings))
    for row, action, verdict in zip(rows.tolist(), actions, good, strict=True):
        reading.judge(tuple(row), action, verdict)
    cut = drawn.randrange(len(rows))
    coded.judge_rows(rows[:cut], actions[:cut], good[:cut])
    coded.judge_rows(rows[cut:], actions[cut:], good[cut:])
    assert coded.view == reading.view and coded.cases == reading.cases and coded.frames == reading.frames
    queries = [(tuple(drawn.randrange(4) for _ in range(probes)), action) for action in range(2) for _ in range(6)]
    assert [coded.votes(*query) for query in queries] == [reading.votes(*query) for query in queries]


def test_a_coded_learner_refuses_readings_that_are_not_codes() -> None:
    learner = Inquiry(range(2), lambda situation, probe: situation[probe], largest=1, coded=True)
    with pytest.raises(ValueError, match="non-negative integers"):
        learner.judge_rows(np.array([[0, -1]]), [0], [True])
    with pytest.raises(ValueError, match="non-negative integers"):
        learner.judge(("a", 0), 0, True)
    with pytest.raises(ValueError, match="only a coded learner"):
        Inquiry(range(2), lambda situation, probe: situation[probe], largest=1).judge_rows(np.zeros((1, 2)), [0], [True])


MASK = (1 << 64) - 1


def mixed(state: int) -> int:
    """SplitMix64's finaliser, as the native learner and tests/learning/inquiry_world.elisa compute it."""
    state = (state + 0x9E3779B97F4A7C15) & MASK
    state = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    state = ((state ^ (state >> 27)) * 0x94D049BB133111EB) & MASK
    return state ^ (state >> 31)


def world_reading(step: int, offer: int, probe: int) -> int:
    return mixed((step * 1000003 + offer * 101 + probe) & MASK) % 4


def world_good(step: int, offer: int) -> bool:
    return world_reading(step, offer, 1) < 2 or (offer == 2 and world_reading(step, offer, 3) == world_reading(step, offer, 4))


class SplitMixGuesses(Random):
    """Guesses drawn as the native learner draws them."""

    def __init__(self, seed: int) -> None:
        super().__init__(seed)
        self.state = seed

    def choice(self, kept: Sequence[int]) -> int:  # type: ignore[override]
        self.state = mixed(self.state)
        return kept[self.state % len(kept)]


@pytest.fixture(scope="module")
def world(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The test world in tests/learning/inquiry_world.elisa, built with the compiler the environment names."""
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build the test world")
    built = tmp_path_factory.mktemp("world") / "inquiry_world.so"
    native.build_expert(Path(compiler), Path(__file__).with_name("inquiry_world.elisa"), Path(runtime), built)
    return built


@pytest.mark.parametrize(("largest", "price", "limit"), [(1, 1.0, None), (2, 1.0, None), (2, 0.5, 2), (3, 2.0, None)])
@pytest.mark.parametrize(("pairs", "coarsest"), [(False, False), (True, False), (False, True), (True, True)])
@pytest.mark.parametrize("seed", range(5))
def test_the_native_loop_learns_as_the_python_learner(world: Path, seed: int, largest: int, price: float,
                                                      limit: int | None, pairs: bool, coarsest: bool) -> None:
    """Against the same world, the learner run in Elisa chooses, is judged and grows its view exactly as an
    ``Inquiry`` choosing and judging step by step."""
    run = World(world).inquire(steps=150, probes=6, largest=largest, seed=seed, price=price, limit=limit, pairs=pairs,
                               coarsest=coarsest)
    inquiry = Inquiry(range(6), read, largest=largest, price=price, limit=limit, pairs=pairs, coarsest=coarsest,
                      coded=True)
    guesses, actions, verdicts = SplitMixGuesses(seed), [], []
    for step in range(150):
        offers = [(tuple(world_reading(step, offer, probe) for probe in range(6)), offer) for offer in range(3)]
        chosen = inquiry.choose(offers, guesses)
        inquiry.judge(offers[chosen][0], chosen, world_good(step, chosen))
        actions.append(chosen)
        verdicts.append(world_good(step, chosen))
    assert (run.actions, run.verdicts, run.view) == (actions, verdicts, inquiry.view)


@pytest.mark.parametrize("turns", [[(1, 0, 2, 3, 4, 5)], [(5, 4, 3, 2, 1, 0), (2, 3, 0, 1, 4, 5)]])
@pytest.mark.parametrize(("largest", "price"), [(1, 1.0), (2, 0.5)])
@pytest.mark.parametrize(("sheds", "alike"), [(False, False), (True, False), (False, True), (True, True)])
@pytest.mark.parametrize("seed", range(5))
def test_the_native_loop_joins_actions_under_turns_as_the_python_learner(world: Path, seed: int, largest: int,
                                                                          price: float, sheds: bool, alike: bool,
                                                                          turns: list[tuple[int, ...]]) -> None:
    """With turns, the learner run in Elisa joins actions, reads each through its frame and learns step by step
    as an ``Inquiry`` with the same turns."""
    run = World(world).inquire(steps=150, probes=6, largest=largest, seed=seed, price=price, turns=turns, sheds=sheds,
                               alike=alike)
    inquiry = Inquiry(range(6), read, largest=largest, price=price, turns=turns, sheds=sheds, alike=alike, coded=True)
    guesses, actions, verdicts = SplitMixGuesses(seed), [], []
    for step in range(150):
        offers = [(tuple(world_reading(step, offer, probe) for probe in range(6)), offer) for offer in range(3)]
        chosen = inquiry.choose(offers, guesses)
        inquiry.judge(offers[chosen][0], chosen, world_good(step, chosen))
        actions.append(chosen)
        verdicts.append(world_good(step, chosen))
    assert (run.actions, run.verdicts, run.view) == (actions, verdicts, inquiry.view)


@pytest.mark.parametrize(("shortlist", "turns", "alike"), [(1, [], False), (2, [], False), (2, [(5, 4, 3, 2, 1, 0)], True)])
@pytest.mark.parametrize("seed", range(5))
def test_the_native_loop_counts_a_shortlist_as_the_python_learner(world: Path, seed: int, shortlist: int,
                                                                  turns: list[tuple[int, ...]], alike: bool) -> None:
    """With a shortlist, the native loop grows its view and ranks pivots as an ``Inquiry`` with the same shortlist."""
    run = World(world).inquire(steps=150, probes=6, largest=3, seed=seed, shortlist=shortlist, turns=turns, alike=alike,
                               pairs=True)
    inquiry = Inquiry(range(6), read, largest=3, shortlist=shortlist, turns=turns, alike=alike, pairs=True, coded=True)
    guesses, actions, verdicts = SplitMixGuesses(seed), [], []
    for step in range(150):
        offers = [(tuple(world_reading(step, offer, probe) for probe in range(6)), offer) for offer in range(3)]
        chosen = inquiry.choose(offers, guesses)
        inquiry.judge(offers[chosen][0], chosen, world_good(step, chosen))
        actions.append(chosen)
        verdicts.append(world_good(step, chosen))
    assert (run.actions, run.verdicts, run.view) == (actions, verdicts, inquiry.view)


def test_the_native_loop_stops_where_the_world_ends(world: Path) -> None:
    """The test world ends after 400 steps; the learner reports the steps run, and learns the probe that matters."""
    run = World(world).inquire(steps=1000, probes=6, largest=2, seed=3)
    assert len(run.actions) == len(run.verdicts) == 400
    assert 1 in run.view
    assert sum(run.verdicts[-100:]) > sum(run.verdicts[:100])


def test_the_native_loop_refuses_a_library_without_a_world(tmp_path: Path) -> None:
    with pytest.raises(Exception, match="error code 3"):
        World(tmp_path / "missing.so").inquire(steps=1, probes=2, largest=1)


def _reference_shed(learner: Inquiry) -> list[int]:
    """The view ``_shed`` kept by its NumPy search: only the probes of each action's cheapest set of the view; among equals the smallest, then first."""
    codes, actions, good = learner._shared()
    kinds = int(actions.max()) + 1
    least, kept = np.full(kinds, np.inf), [()] * kinds
    for size in range(min(learner.largest, len(learner.view)) + 1):
        for subset in combinations(learner.view, size):
            _, classes = np.unique(codes[:, subset], axis=0, return_inverse=True)
            keys = classes.reshape(-1) * kinds + actions
            counts = [np.bincount(keys[verdict], minlength=(int(keys.max()) // kinds + 1) * kinds)
                      .reshape(-1, kinds) for verdict in (good, ~good)]
            costs = np.minimum(*counts).sum(axis=0) + learner.price * np.count_nonzero(counts[0] + counts[1], axis=0)
            for kind in np.flatnonzero(costs < least):
                least[kind], kept[kind] = costs[kind], subset
    used = {index for subset in kept for index in subset}
    return [index for index in learner.view if index in used]


@pytest.mark.parametrize("seed", range(30))
def test_native_shedding_keeps_what_the_numpy_search_keeps(seed: int) -> None:
    drawn = Random(seed)
    probes = drawn.randint(2, 7)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=drawn.randint(0, 3),
                      price=drawn.choice([0.0, 0.5, 1.0, 3.0]))
    target = drawn.sample(range(probes), 2)
    for _ in range(drawn.randint(1, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        learner.cases.append((situation, drawn.randrange(3), situation[target[0]] == situation[target[1]]))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    learner.view = drawn.sample(range(probes), drawn.randint(0, probes))
    expected = _reference_shed(learner)
    learner._shed()
    assert learner.view == expected


def _reference_align(learner: Inquiry) -> dict[Hashable, tuple[Hashable, int]]:
    """The frames ``_align`` chose by its NumPy search: let each action join an earlier one under the turn that explains the two most cheaply together."""
    raw, good = np.array(learner._codes), np.array(learner._good)
    labels = [action for _, action, _ in learner.cases]
    turns = np.array(learner.turns)
    frames: dict[Hashable, tuple[Hashable, int]] = {}
    groups: dict[Hashable, tuple[np.ndarray, np.ndarray, float]] = {}
    for action in dict.fromkeys(labels):
        rows = np.array([label == action for label in labels])
        mine, verdicts = raw[rows], good[rows]
        alone = learner._single(mine, verdicts)
        offers = [(apart + alone - learner._single(np.vstack((codes, mine[:, turns[place]])),
                                                np.concatenate((others, verdicts))),
                   (len(others) + len(verdicts)) ** 0.5 if learner.alike or learner.steady else 0.0, other, place)
                  for other, (codes, others, apart) in groups.items() for place in range(len(turns))]
        group, turn = action, 0
        if offers:
            best = max(offers, key=lambda offer: offer[0])
            held = learner.frames.get(action)
            kept = next((offer for offer in offers if offer[2:] == held and offer[0] >= best[0] - offer[1]), best)
            if kept[0] > -kept[1]:
                group, turn = kept[2:]
        frames[action] = group, turn
        if group == action:
            groups[action] = mine, verdicts, alone
        else:
            codes, others = np.vstack((groups[group][0], mine[:, turns[turn]])), np.concatenate((groups[group][1], verdicts))
            groups[group] = codes, others, learner._single(codes, others)
    return frames


@pytest.mark.parametrize("seed", range(30))
def test_native_alignment_joins_actions_as_the_numpy_search(seed: int) -> None:
    """Actions mirrored by a turn join one group under that turn, and a held join stays within its weight."""
    drawn = Random(seed)
    probes = drawn.choice([2, 4])
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=1,
                      turns=[tuple(reversed(range(probes)))], alike=drawn.random() < 0.5,
                      price=drawn.choice([0.0, 0.5, 1.0]))
    for _ in range(drawn.randint(1, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        action = drawn.randrange(4)
        read = situation[0] if action % 2 == 0 else situation[-1]
        learner.cases.append((situation, action, read == 1 if drawn.random() < 0.9 else read != 1))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    actions = list(dict.fromkeys(action for _, action, _ in learner.cases))
    learner.frames = {action: (drawn.choice(actions), drawn.randrange(2)) for action in actions if drawn.random() < 0.5}
    expected = _reference_align(learner)
    learner._align()
    assert learner.frames == expected


def _reference_liken(learner: Inquiry) -> dict[Hashable, tuple[int, ...]]:
    """The likenesses ``_liken`` took by its NumPy search: for each shared action, take each turn for a likeness unless its judgements and their turned copies cost
    more together than twice apart by more than chance allows (54.10)."""
    codes, actions, good, groups = learner._plain()
    likenesses: dict[Hashable, tuple[int, ...]] = {}
    for kind, group in enumerate(groups):
        mine, verdicts = codes[actions == kind], good[actions == kind]
        most = 2 * learner._single(mine, verdicts) + len(verdicts) ** 0.5
        same = tuple(place for place in range(1, len(learner.turns))
                     if learner._single(np.vstack((mine, mine[:, learner.turns[place]])), np.tile(verdicts, 2)) < most)
        if same:
            likenesses[group] = same
    return likenesses


@pytest.mark.parametrize("seed", range(30))
def test_native_likenesses_are_those_of_the_numpy_search(seed: int) -> None:
    drawn = Random(seed)
    probes = drawn.choice([2, 4])
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=1,
                      turns=[tuple(reversed(range(probes))), tuple(range(1, probes)) + (0,)],
                      price=drawn.choice([0.0, 0.5, 1.0]))
    symmetric = drawn.random() < 0.5
    for _ in range(drawn.randint(1, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        verdict = (situation[0] == situation[-1]) if symmetric else situation[0] == 1
        learner.cases.append((situation, drawn.randrange(3), verdict if drawn.random() < 0.9 else not verdict))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    expected = _reference_liken(learner)
    learner._liken()
    assert learner.same == expected


def _reference_pivot(learner: Inquiry) -> dict[Hashable, int]:
    """The pivots ``_pivot`` chose by its Python search: for each shared action with a likeness, tell the alike images apart by the probe that leaves its
    judgements cheapest to explain by one probe."""
    codes, actions, good, groups = learner._plain()
    pivots: dict[Hashable, int] = {}
    for kind, group in enumerate(groups):
        same = learner.same.get(group)
        if not same:
            continue
        mine, verdicts = codes[actions == kind], good[actions == kind]
        candidates = (range(len(learner.probes)) if learner.shortlist is None
                      else np.argsort(_reference_ranked(mine, verdicts, learner.price), kind="stable")[:learner.shortlist].tolist())
        best = learner.pivot.get(group)
        least = learner._single(learner._imaged(mine, same, best), verdicts)
        for pivot in candidates:
            offer = learner._single(learner._imaged(mine, same, pivot), verdicts)
            if offer < least:
                least, best = offer, pivot
        if best is not None:
            pivots[group] = best
    return pivots


@pytest.mark.parametrize("seed", range(30))
def test_native_pivots_are_those_of_the_python_search(seed: int) -> None:
    drawn = Random(seed)
    probes = drawn.choice([3, 4])
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=1,
                      turns=[tuple(reversed(range(probes))), tuple(range(1, probes)) + (0,)],
                      price=drawn.choice([0.0, 0.5, 1.0]), shortlist=drawn.choice([None, 2]))
    for _ in range(drawn.randint(2, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        verdict = situation[0] < situation[-1] if drawn.random() < 0.9 else situation[1] == 0
        learner.cases.append((situation, drawn.randrange(3), verdict))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(verdict)
    learner.view = drawn.sample(range(probes), drawn.randint(0, 2))
    groups = list(dict.fromkeys(action for _, action, _ in learner.cases))
    learner.same = {group: tuple(drawn.sample([1, 2], drawn.randint(1, 2))) for group in groups if drawn.random() < 0.8}
    learner.pivot = {group: drawn.randrange(probes) for group in learner.same if drawn.random() < 0.4}
    expected = _reference_pivot(learner)
    learner._pivot()
    assert learner.pivot == expected


def _reference_ranked(codes: np.ndarray, good: np.ndarray, price: float) -> np.ndarray:
    """The cost of explaining judgements by each probe alone, by NumPy counts."""
    values, probes = int(codes.max()) + 1, codes.shape[1]
    keys = codes + np.arange(probes) * values
    counts = [np.bincount(keys[verdict].ravel(), minlength=probes * values).reshape(probes, values)
              for verdict in (good, ~good)]
    return np.minimum(*counts).sum(axis=1) + price * np.count_nonzero(counts[0] + counts[1], axis=1)


def _reference_offers(learner: Inquiry, view: list[int]) -> tuple[float, np.ndarray]:
    """The cost ``view`` leaves and each probe's offer, a shortlist counted exactly as the earlier Python growth did."""
    codes, actions, good = learner._shared()
    if learner.shortlist is None or learner.largest <= 2 or codes.shape[1] <= learner.shortlist + len(view):
        return learner._costs(codes, actions, good, learner.largest, view)
    _, rough = learner._costs(codes, actions, good, 2, view)
    rough[view] = np.inf
    listed = np.array([*view, *np.argsort(rough, kind="stable")[:learner.shortlist]])
    least, exact = learner._costs(codes[:, listed], actions, good, learner.largest, range(len(view)))
    offers = np.full(codes.shape[1], np.inf)
    offers[listed] = exact
    return least, offers


def _reference_listed_growth(learner: Inquiry) -> list[int]:
    """The view the earlier Python growth loop reached with a shortlist, pairs and the coarsest choice."""
    view = list(learner.view)
    codes = learner._shared()[0]
    while True:
        current, offers = _reference_offers(learner, view)
        offers[view] = np.inf
        best = int(offers.argmin())
        if learner.coarsest and offers[best] < current:
            best = min(np.flatnonzero(offers <= offers[best] + 1e-9).tolist(), key=lambda index: len(np.unique(codes[:, index])))
        if learner.limit is not None and len(view) >= learner.limit:
            break
        if offers[best] < current:
            view.append(best)
            continue
        found, least = None, current
        for first in range(len(learner.probes)) if learner.pairs else ():
            if first not in view:
                widened = _reference_offers(learner, [*view, first])[1]
                widened[[*view, first]] = np.inf
                if widened.min() < least:
                    least, found = float(widened.min()), (first, int(widened.argmin()))
        if found is None:
            break
        view.extend(found)
    return view


@pytest.mark.parametrize("seed", range(30))
def test_native_growth_with_a_shortlist_is_the_python_loop(seed: int) -> None:
    """With a shortlist, only the probes cheapest by sets of two are counted exactly, as the Python loop did."""
    drawn = Random(seed)
    probes = drawn.randint(5, 9)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=3,
                      price=drawn.choice([0.0, 0.5, 1.0]), limit=drawn.choice([None, None, 3]),
                      shortlist=drawn.randint(1, 3), pairs=drawn.random() < 0.5, coarsest=drawn.random() < 0.5)
    target = drawn.sample(range(probes), 3)
    for _ in range(drawn.randint(20, 70)):
        situation = tuple(drawn.randrange(drawn.choice([2, 3])) for _ in range(probes))
        verdict = (situation[target[0]] + situation[target[1]] + situation[target[2]]) % 2 == 0
        learner.cases.append((situation, drawn.randrange(2), verdict))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(verdict)
    learner.view = drawn.sample(range(probes), drawn.randint(0, 1))
    held, expected = len(learner.view), _reference_listed_growth(learner)
    assert learner._grow() == (len(expected) > held)
    assert learner.view == expected


@pytest.mark.parametrize("seed", range(20))
def test_native_pivot_candidates_are_the_cheapest_probes_alone(seed: int) -> None:
    generator = np.random.default_rng(seed)
    codes = generator.integers(0, 4, size=(int(generator.integers(1, 30)), 6))
    good = generator.random(len(codes)) < 0.5
    price, count = float(generator.choice([0.0, 0.5, 1.0])), int(generator.integers(1, 7))
    listed = np.zeros(count, dtype=np.int64)
    found = native.load("episodes").pivot_candidates(codes.astype(np.int64).ravel(), 6, good.astype(np.uint8), price, listed)
    expected = np.argsort(_reference_ranked(codes, good, price), kind="stable")[:count]
    assert listed[:found].tolist() == expected.tolist()
