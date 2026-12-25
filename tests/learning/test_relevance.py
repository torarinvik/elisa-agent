import pickle
from itertools import product
from math import comb
from random import Random
from typing import Any

import numpy as np
import pytest
from learner_references import ReferenceRelevance

from nca.learning.relevance import Relevance, RelevanceReplayWorkspace, replay_histories


def test_a_judgement_carries_to_observations_agreeing_on_what_matters() -> None:
    relevance = Relevance(3, largest=1)
    relevance.judge((1, 0, 0), "take", True)
    relevance.judge((0, 0, 0), "take", False)
    relevance.judge((1, 1, 1), "take", True)
    good, bad = relevance.votes((1, 1, 0), "take")
    assert good > bad and relevance.votes((0, 1, 1), "take") == (0, 1)


def test_a_correct_teacher_is_bounded_by_the_set_that_matters() -> None:
    """A choice among candidates whose acceptability reads components 2 and 5 of eight (THEORY 53.4)."""
    rng, relevance, takeovers = Random(7), Relevance(8, largest=2), 0

    def acceptable(observation: tuple[int, ...]) -> bool:
        return observation[2] == 1 and observation[5] == 0

    for _ in range(400):
        candidates = [tuple(rng.randrange(2) for _ in range(8)) for _ in range(6)]
        good = [candidate for candidate in candidates if acceptable(candidate)]
        chosen = candidates[relevance.choose([(candidate, "take") for candidate in candidates], rng)]
        if good and not acceptable(chosen):
            takeovers += 1
            relevance.judge(chosen, "take", False)
            relevance.judge(good[0], "take", True)
    assert takeovers <= 1 * 2**2 + sum(comb(8, size) for size in range(3))
    for observation in product(range(2), repeat=8):
        good, bad = relevance.votes(observation, "take")
        assert (good > bad) == acceptable(observation) or good == bad == 0


def test_a_teacher_who_contradicts_themselves_is_outweighed_not_obeyed() -> None:
    """One judgement in ten is reversed: refuting sets loses every one, weighing them keeps the right one ahead."""
    rng = Random(3)
    judgements = [(observation, (observation[1] == 1) != (rng.random() < 0.1))
                  for observation in (tuple(rng.randrange(2) for _ in range(6)) for _ in range(300))]
    strict, weighed = Relevance(6, largest=2), Relevance(6, largest=2, keep=0.5)
    for observation, good in judgements:
        strict.judge(observation, "take", good)
        weighed.judge(observation, "take", good)
    assert strict.surviving((0,) * 6) == 0 and weighed.judgements == 300
    for observation in product(range(2), repeat=6):
        good, bad = weighed.votes(observation, "take")
        assert (good > bad) == (observation[1] == 1)


def test_a_component_that_never_recurs_does_not_cost_the_sets_that_predict() -> None:
    """Component 0 is a serial number. A set over it is never contradicted, and predicts nothing (THEORY 53.5)."""
    rng, relevance = Random(3), Relevance(3, largest=2, keep=0.3)
    for serial in range(600):
        observation = (serial, rng.randrange(2), rng.randrange(2))
        relevance.judge(observation, "take", (observation[1] == 1) != (rng.random() < 0.1))
    for serial, first, second in product((1000, 1001), range(2), range(2)):
        good, bad = relevance.votes((serial, first, second), "take")
        assert (good > bad) == (first == 1) and good != bad


def test_the_direction_of_an_ordered_component_is_learned_from_the_teachers_choices() -> None:
    """Acceptability reads component 0; among acceptable candidates the teacher takes the largest component 1."""

    def takeovers(relevance: Relevance) -> int:
        rng, count = Random(5), 0
        for _ in range(300):
            candidates = [(rng.randrange(2), rng.randrange(10)) for _ in range(6)]
            acceptable = [candidate for candidate in candidates if candidate[0] == 1]
            if not acceptable:
                continue
            best = max(acceptable, key=lambda candidate: candidate[1])
            chosen = candidates[relevance.choose([(candidate, "take") for candidate in candidates], rng)]
            if chosen[0] != 1 or chosen[1] != best[1]:
                count += 1
                relevance.judge(chosen, "take", False)
                relevance.judge(best, "take", True)
                relevance.prefer(best, [candidate for candidate in candidates if candidate != best], "take")
        return count

    ordered, symbols = Relevance(2, largest=1, keep=0.3, ordered=(1,)), Relevance(2, largest=1, keep=0.3)
    assert 4 * takeovers(ordered) < takeovers(symbols)
    assert ordered.direction(1) > 0 and symbols.judgements > ordered.judgements


def test_each_context_finds_its_own_components() -> None:
    relevance = Relevance(3, largest=1, always=(0,))
    for context, matters in (("a", 1), ("b", 2)):
        for values in product(range(2), repeat=2):
            observation = (context, *values)
            relevance.judge(observation, "take", observation[matters] == 1)
    assert relevance.votes(("a", 1, 0), "take")[0] > 0 and relevance.votes(("b", 1, 0), "take")[1] > 0
    assert relevance.surviving(("a", 0, 0)) == relevance.surviving(("b", 0, 0)) == 1


def test_actions_kept_apart_find_their_own_components() -> None:
    """Action ``a`` is good where component 0 is set and ``b`` where component 1 is: no one component serves both."""
    together, apart = Relevance(2, largest=1, keep=0.3), Relevance(2, largest=1, keep=0.3, apart=True)
    for observation in product(range(2), repeat=2):
        for relevance in (together, apart):
            relevance.judge(observation, "a", observation[0] == 1)
            relevance.judge(observation, "b", observation[1] == 1)
    assert apart.surviving((0, 0), "a") == apart.surviving((0, 0), "b") == 3
    for observation in product(range(2), repeat=2):
        good, bad = apart.votes(observation, "a")
        assert (good > bad) == (observation[0] == 1)
        good, bad = apart.votes(observation, "b")
        assert (good > bad) == (observation[1] == 1)
    weights = [together.votes((1, 0), "a"), apart.votes((1, 0), "a")]
    assert weights[1][0] - weights[1][1] > weights[0][0] - weights[0][1]


def test_a_guess_avoids_pairs_judged_bad() -> None:
    relevance = Relevance(2, largest=1)
    relevance.judge((0, 0), "take", False)
    relevance.judge((1, 0), "take", True)
    assert relevance.surviving((0, 0)) == 1
    pairs = [((0, 1), "take"), ((2, 1), "take")]
    assert all(relevance.choose(pairs, Random(seed)) == 1 for seed in range(20))
    assert relevance.choose([((0, 1), "take"), ((1, 1), "take")], Random(0)) == 1


def test_malformed_observations_and_sets_are_refused() -> None:
    with pytest.raises(ValueError, match="distinct"):
        Relevance(2, largest=1, always=(0, 0))
    with pytest.raises(ValueError, match="components"):
        Relevance(2, largest=1).votes((0,), "take")
    with pytest.raises(ValueError, match="ordered"):
        Relevance(1, largest=1, ordered=(1,))
    with pytest.raises(ValueError, match="share"):
        Relevance(1, largest=1, keep=1.0)
    with pytest.raises(ValueError, match="nothing"):
        Relevance(1, largest=1).choose([], Random(0))


def test_by_odds_a_set_often_right_outweighs_one_seldom_contradicted() -> None:
    """The first component gives the verdict but for one judgement in ten; the second recurs only at the end."""

    def taught(odds: bool) -> Relevance:
        learner, verdicts = Relevance(2, largest=1, keep=0.3, odds=odds), Random(0)
        for number in range(200):
            good = verdicts.random() < 0.5
            learner.judge((good if number % 10 else not good, number), "take", good)
        for _ in range(3):
            learner.judge((True, "seldom"), "take", False)
        return learner

    counted, weighed = taught(False), taught(True)
    assert (lambda good, bad: bad > good)(*counted.votes((True, "seldom"), "take"))
    assert (lambda good, bad: good > bad)(*weighed.votes((True, "seldom"), "take"))
    assert (lambda good, bad: bad > good)(*weighed.votes((False, "seldom"), "take"))
    fresh = Relevance(1, largest=1, odds=True)
    fresh.judge((1,), "take", True)
    assert fresh.votes((1,), "take") == (0.0, 0.0)
    fresh.judge((1,), "take", True)
    assert (lambda good, bad: good > bad)(*fresh.votes((1,), "take"))


def drawn_rows(rng: Random, count: int, width: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Coded readings, actions and verdicts, most of them told by the first reading."""
    rows = np.array([[rng.randrange(3) for _ in range(width)] for _ in range(count)], dtype=np.int64).reshape(count, width)
    actions = np.array([rng.randrange(3) for _ in range(count)], dtype=np.int64)
    leading = rows[:, 0] if width else np.zeros(count, dtype=np.int64)
    noise = np.array([rng.random() < 0.1 for _ in range(count)], dtype=bool)
    return rows, actions, ((leading + actions) % 2 == 0) ^ noise


@pytest.mark.parametrize("seed", range(40))
def test_rows_of_codes_are_judged_as_one_judgement_at_a_time(seed: int) -> None:
    rng = Random(seed)
    width = rng.randrange(6)
    settings: dict[str, Any] = {"largest": rng.randrange(4), "keep": rng.choice([0.0, 0.3, 0.7]), "odds": rng.random() < 0.3,
                                "apart": rng.random() < 0.6, "always": rng.sample(range(width), min(width, rng.randrange(2)))}
    learner, reference = Relevance(width, coded=True, **settings), ReferenceRelevance(width, **settings)
    for count in (0, 1, 40, 25):
        rows, actions, good = drawn_rows(rng, count, width)
        learner.judge_rows(rows, actions, good)
        for row, action, verdict in zip(rows.tolist(), actions.tolist(), good.tolist(), strict=True):
            reference.judge(tuple(row), action, verdict)
        asked, about, _ = drawn_rows(rng, 12, width)
        about[::5] = 7
        pairs = [(tuple(row), action) for row, action in zip(asked.tolist(), about.tolist(), strict=True)]
        assert learner.votes_rows(asked, about).tolist() == [list(reference.votes(*pair)) for pair in pairs]
        assert learner.choose(pairs, Random(seed)) == reference.choose(pairs, Random(seed))
        learner = pickle.loads(pickle.dumps(learner))
        assert learner.coded and learner.history == reference.history


@pytest.mark.parametrize("dtype", ["u1", ">u2", "u4", ">u8", "i4", ">i8"])
def test_rows_of_any_integers_are_judged_whatever_their_layout(dtype: str) -> None:
    largest = min(np.iinfo(dtype).max, np.iinfo(np.int64).max)
    held = np.array([[largest, 0], [0, largest]], dtype=dtype)
    learner = Relevance(1, largest=1, apart=True, coded=True)
    learner.judge_rows(held[:, :1], np.array([5, 9, 5, 9])[::2], np.array([True, False]))
    held.fill(0)
    assert learner.history == [((largest,), 5, True), ((0,), 5, False)]
    assert learner.votes_rows(np.array([[largest], [0]]), np.array([5, 5])).tolist() == [[1, 0], [0, 1]]


@pytest.mark.parametrize("rows", [
    np.array([[-1]]), np.array([[0.5]]), np.array([[2**63]], dtype=np.uint64), np.array([["a"]]), np.array([[True]]),
    np.array([[0, 0]]), np.array([0]), np.empty((0, 1), dtype=np.int64), np.ma.array([[-1]], mask=[[True]]),
])
def test_refused_rows_teach_nothing(rows: np.ndarray) -> None:
    learner = Relevance(1, largest=1, coded=True)
    learner.judge((0,), 1, True)
    with pytest.raises(ValueError):
        learner.judge_rows(rows, np.array([1]), np.array([False]))
    assert learner.history == [((0,), 1, True)] and learner.votes((0,), 1) == (2, 0)


def test_only_whole_columns_of_a_coded_learner_are_judged() -> None:
    learner, rows = Relevance(1, largest=1, coded=True), np.array([[0], [1]])
    for actions, good in [(np.array([0]), np.array([True, True])), (np.array([0, 1]), np.array([True])),
                          (np.array([0.0, 1.0]), np.array([True, True])), (np.array([0, 1]), np.array([1, 0])),
                          (np.array([0, -1]), np.array([True, True]))]:
        with pytest.raises(ValueError):
            learner.judge_rows(rows, actions, good)
    for reading, action in [("a", 0), (-1, 0), (True, 0), (0, "a"), (0, -1)]:
        with pytest.raises(ValueError, match="non-negative integers"):
            learner.judge((reading,), action, True)
    assert learner.judgements == 0
    with pytest.raises(ValueError, match="only a coded learner"):
        Relevance(1, largest=1).judge_rows(rows, np.array([0, 1]), np.array([True, True]))


def test_codes_that_fall_into_the_same_slot_stay_apart() -> None:
    # Each pair has the same remainder under the modulus that places classes in the table.
    largest = 2**63 - 1
    codes = [0, 2**31 - 1, largest, largest % (2**31 - 1)]
    learner, rows = Relevance(1, largest=2, apart=True, coded=True), np.array(codes)[:, None]
    for repeats in (1, 16):
        learner.judge_rows(np.tile(rows, (repeats, 1)), np.zeros(4 * repeats, dtype=np.int64), np.tile([True, False], 2 * repeats))
        assert learner.votes_rows(rows, np.zeros(4, dtype=np.int64)).tolist() == [[1, 0], [0, 1]] * 2
        assert learner.votes_rows(rows, np.ones(4, dtype=np.int64)).tolist() == [[0, 0]] * 4


def test_an_observation_is_as_long_as_what_is_read_of_it() -> None:
    class Claiming(list[int]):
        def __len__(self) -> int:
            return 2

    learner = Relevance(2, largest=1)
    learner.judge((1, 2), "a", True)
    for observation in (Claiming([3]), Claiming([4, 5, 6])):
        with pytest.raises(ValueError, match="2 components"):
            learner.judge(observation, "b", False)
    # Together the two rows are as long as two observations.
    with pytest.raises(ValueError, match="2 components"):
        learner.choose([(Claiming([3]), "a"), (Claiming([4, 5, 6]), "b")], Random(0))
    assert learner.judgements == 1 and learner.votes([1, 2], "a") == learner.votes((1, 2), "a")


def test_a_guess_is_drawn_even_among_one_and_never_for_a_majority() -> None:
    learner = Relevance(0, largest=0, apart=True)
    learner.judge((), 0, False)
    actual, expected, pairs = Random(1), Random(1), [((), 0), ((), 1)]
    assert learner.choose(pairs, actual) == expected.choice([1])
    learner.judge((), 1, True)
    assert learner.choose(pairs, actual) == 1 and actual.getstate() == expected.getstate()
    for _ in range(128):
        learner.judge((), 1, False)
    assert learner.choose(pairs, actual) == expected.choice([1]) and actual.getstate() == expected.getstate()


@pytest.mark.parametrize("shared", [True, False])
@pytest.mark.parametrize("width, steps", [(3, 25), (0, 8), (2, 0)])
@pytest.mark.parametrize("odds, keep", [(True, 0.0), (False, 0.5), (False, 0.0)])
def test_replay_histories_isolates_each_learner(shared: bool, width: int, steps: int, odds: bool, keep: float) -> None:
    rng = np.random.default_rng(114)
    rows = rng.integers(3, size=(4, steps, width * 2))[:, :, ::2]
    actions = rng.integers(3, size=(4, steps))
    good = rng.integers(2, size=actions.shape, dtype=np.bool_)
    asked = np.tile(np.array([0, 1, 2, -1, 3]), (4, 1))
    queries = rng.integers(3, size=(4, width) if shared else (*asked.shape, width))
    actual = replay_histories(rows, actions, good, queries, asked, action_count=3, largest=2, odds=odds, keep=keep)
    for index in range(4):
        reference = Relevance(width, largest=2, apart=True, odds=odds, keep=keep)
        for row, action, verdict in zip(rows[index].tolist(), actions[index].tolist(), good[index].tolist(), strict=True):
            reference.judge(tuple(row), action, verdict)
        observations = [queries[index]] * 5 if shared else queries[index]
        expected = [reference.votes(tuple(row.tolist()), action)
                    for row, action in zip(observations, asked[index].tolist(), strict=True)]
        np.testing.assert_allclose(actual.tolist()[index], expected, rtol=1e-13)


def test_replay_histories_checks_actions_even_without_components() -> None:
    rows = np.empty((2, 1, 0), dtype=np.int64)
    good = np.ones((2, 1), dtype=np.bool_)
    asked = np.zeros((2, 1), dtype=np.int64)
    for action in [-1, 1]:
        with pytest.raises(ValueError):
            replay_histories(rows, np.array([[0], [action]]), good, rows, asked, action_count=1, largest=0)
    empty = replay_histories(rows, asked, good, rows[:, :0], asked[:, :0], action_count=1, largest=0)
    assert empty.shape == (2, 0, 2)


def test_a_workspace_answers_as_a_fresh_one_whatever_it_held() -> None:
    rng, workspace = Random(5), RelevanceReplayWorkspace()
    for step in range(60):
        width, histories, steps = rng.randrange(4), rng.randrange(1, 4), rng.choice([0, 1, 40, 200])
        rows, actions, good = drawn_rows(rng, histories * steps, width)
        queries, asked, _ = drawn_rows(rng, histories * 3, width)
        columns = (rows.reshape(histories, steps, width), actions.reshape(histories, steps), good.reshape(histories, steps),
                   queries.reshape(histories, 3, width), asked.reshape(histories, 3))
        settings: dict[str, Any] = {"action_count": 3, "largest": rng.randrange(3), "odds": rng.random() < 0.5}
        seeds = np.arange(histories) * step
        for asking in ({}, {"choice_seeds": seeds}):
            kept = replay_histories(*columns, **settings, **asking, workspace=workspace)
            assert kept.tolist() == replay_histories(*columns, **settings, **asking).tolist()
        assert seeds.tolist() == [step * history for history in range(histories)]
        if steps:
            with pytest.raises(ValueError, match="outside the action range"):
                replay_histories(*columns, **settings | {"action_count": int(actions.max())}, workspace=workspace)
