from itertools import combinations, product
from math import comb
from random import Random

import pytest

from nca.learning.relevance import Relevance, ReplayedRelevance, replay_histories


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


@pytest.mark.parametrize("seed", range(40))
def test_replayed_relevance_votes_as_relevance_with_actions_apart(seed: int) -> None:
    drawn = Random(seed)
    width, largest = drawn.randint(1, 5), drawn.randint(0, 3)
    keep, odds = drawn.choice([0.0, 0.3, 0.7]), drawn.random() < 0.3
    rows = [tuple(drawn.randrange(3) for _ in range(width)) for _ in range(drawn.randint(1, 60))]
    actions = [drawn.randrange(3) for _ in rows]
    goods = [(row[0] + action) % 2 == 0 if drawn.random() > 0.1 else drawn.random() < 0.5
             for row, action in zip(rows, actions, strict=True)]
    reference = Relevance(width, largest=largest, keep=keep, apart=True, odds=odds)
    replayed = ReplayedRelevance(width, largest=largest, keep=keep, odds=odds)
    for row, action, good in zip(rows, actions, goods, strict=True):
        reference.judge(row, action, good)
        replayed.judge(row, action, good)
    pairs = [(tuple(drawn.randrange(4) for _ in range(width)), drawn.randrange(4)) for _ in range(20)]
    assert replayed.choose(pairs, Random(seed)) == reference.choose(pairs, Random(seed))
    assert [tuple(votes) for votes in replayed.votes_many(pairs).tolist()] == [reference.votes(*pair) for pair in pairs]
    assert replayed.choose(pairs, Random(seed)) == reference.choose(pairs, Random(seed))


@pytest.mark.parametrize("seed", range(10))
def test_replayed_relevance_votes_as_relevance_between_judgements(seed: int) -> None:
    drawn = Random(seed)
    width, largest, keep, odds = drawn.randint(2, 6), drawn.randint(1, 3), drawn.choice([0.0, 0.5]), seed % 3 == 0
    reference = Relevance(width, largest=largest, keep=keep, apart=True, odds=odds)
    replayed = ReplayedRelevance(width, largest=largest, keep=keep, odds=odds)
    for _ in range(150):
        row, action = tuple(drawn.randrange(3) for _ in range(width)), drawn.randrange(5)
        pairs = [(row, choice) for choice in range(5)]
        assert [tuple(votes) for votes in replayed.votes_many(pairs).tolist()] == [reference.votes(*pair) for pair in pairs]
        good = row[0] == row[-1] if drawn.random() > 0.1 else drawn.random() < 0.5
        reference.judge(row, action, good)
        replayed.judge(row, action, good)


def test_replay_flushes_empty_queries_and_counts_each_judgement_once() -> None:
    learner = ReplayedRelevance(0, largest=2)
    learner.judge((), "a", True)
    assert learner.votes_many([]).shape == (0, 2)
    assert learner.votes((), "a") == (1.0, 0.0)
    learner.judge((), "a", False)
    assert learner.votes((), "a") == (0.0, 0.0)
    assert learner.votes((), "unknown") == (0.0, 0.0)
    assert learner.judgements == 2


def test_replay_rejects_mutation_from_a_verdict_before_state_is_corrupted() -> None:
    import numpy as np

    learner = ReplayedRelevance(1, largest=1, values={0: 0, 1: 1})
    learner.judge((0,), "first", True)

    class ReentrantVerdict:
        def __bool__(self) -> bool:
            learner.judge((1,), "nested", True)
            return True

    with pytest.raises(RuntimeError, match="already processing"):
        learner.judge_coded(np.array([[1]], dtype=np.int64), ["outer"], [ReentrantVerdict()])
    assert learner.judgements == 1
    assert learner.votes((0,), "first") == (2.0, 0.0)
    assert learner.votes((1,), "nested") == (0.0, 0.0)
    learner.judge_coded(np.array([[1]], dtype=np.int64), ["outer"], [True])
    assert learner.judgements == 2
    assert learner.votes((1,), "outer") == (2.0, 0.0)


def test_replay_rejects_recursive_queries_during_label_lookup() -> None:
    learner = ReplayedRelevance(1, largest=1)
    learner.judge((0,), "a", True)

    class ReentrantLabel(str):
        def __hash__(self) -> int:
            learner.votes((0,), "a")
            return super().__hash__()

    with pytest.raises(RuntimeError, match="already processing"):
        learner.votes((0,), ReentrantLabel("a"))
    assert learner.judgements == 1
    assert learner.votes((0,), "a") == (2.0, 0.0)


def test_replay_capacity_and_query_failures_leave_state_and_tallies_unchanged() -> None:
    from array import array

    learner = ReplayedRelevance(1, largest=1)
    records = learner._fresh_records(1)
    classes = learner._fresh_classes(4)
    state = (*records, *classes)
    before = [part.copy() for part in state]
    query = array("q", [0])
    tallies = array("d", [-1, -1])
    replay = learner._native.relevance_replay

    def count(actions: list[int], width: int = 1) -> int:
        return int(replay(*state, 1, 1, 0.0, 1e-9, False, array("q", [0] * len(actions)),
                          array("q", actions), bytes([1] * len(actions)), query[:width], query, tallies))

    assert count([0, 0]) == 1
    assert count([1]) == 2
    assert count([2**63 - 1]) == 2
    with pytest.raises(learner._native.EpisodeError):
        count([0], 0)
    assert all((now == old).all() for now, old in zip(state, before, strict=True))
    assert list(tallies) == [-1, -1]
    assert count([0]) == 0
    assert list(tallies) == [2, 0]


def test_replay_workspace_keeps_results_independent_across_calls() -> None:
    import numpy as np

    from nca.learning.relevance import RelevanceReplayWorkspace

    workspace = RelevanceReplayWorkspace()
    rows = np.array([[[0], [0]], [[1], [1]]], dtype=np.int64)
    actions = np.zeros((2, 2), dtype=np.int64)
    good = np.array([[True, True], [False, False]])
    queries = rows[:, -1]
    asked = np.zeros((2, 1), dtype=np.int64)
    settings = dict(action_count=1, largest=1, workspace=workspace)
    first = replay_histories(rows, actions, good, queries, asked, **settings)
    assert first.tolist() == [[[2, 0]], [[0, 2]]]
    cached = workspace._cache
    second = replay_histories(rows, actions, ~good, queries, asked, **settings)
    assert second.tolist() == [[[0, 2]], [[2, 0]]]
    assert first.tolist() == [[[2, 0]], [[0, 2]]]
    assert workspace._cache is cached
    with pytest.raises(ValueError, match="reserved action range"):
        replay_histories(rows, actions + 1, good, queries, asked, **settings)
    assert replay_histories(rows, actions, good, queries, asked, **settings).tolist() == first.tolist()
    assert workspace._cache is cached
    seeds = np.array([21, 55], dtype=np.int64)
    chosen = replay_histories(rows, actions, good, queries, asked, **settings, odds=True, choice_seeds=seeds)
    expected = replay_histories(rows, actions, good, queries, asked, action_count=1, largest=1,
                                odds=True, choice_seeds=seeds)
    assert np.array_equal(chosen, expected)
    assert seeds.tolist() == [21, 55]
    assert workspace._cache is cached
    fresh = replay_histories(rows[:, :1], actions[:, :1], good[:, :1], queries, asked, **settings)
    assert fresh.tolist() == first.tolist()
    assert workspace._cache is not cached


def test_shared_native_class_capacity_matches_the_checked_load_bound() -> None:
    from nca.learning import relevance

    learner = ReplayedRelevance(3, largest=2)
    kernel = learner._native
    rng = Random(161)
    for _ in range(512):
        current = 1 << rng.randrange(11)
        used = rng.randrange(current + 1)
        sets = rng.randrange(1, 64)
        rows = rng.randrange(512)
        needed = 2 * (used + sets * rows)
        expected = max(current, 1 << max(0, needed - 1).bit_length())
        assert kernel.relevance_table_slots(current, used, sets, rows, 2) == expected
    for invalid in ((3, 0, 1, 1, 2), (64, 0, 0, 1, 2), (64, 0, 1, 2**63, 2), (64, 0, 1, 1, 2**63)):
        with pytest.raises(kernel.EpisodeError) as error:
            kernel.relevance_table_slots(*invalid)
        assert error.value.variant == "ResourceLimit"

    from unittest.mock import patch

    relevance._replay_table_slots.cache_clear()
    with patch.object(kernel, "relevance_table_slots", wraps=kernel.relevance_table_slots) as capacity:
        first_records, first = learner._reserve(4, 2)
        assert len(first[1]) == 2 * 64
        learner._reserve(4, 2)
        assert capacity.call_count == 1
        learner._records, learner._classes = first_records, first
        first[2][0] = 30
        _, grown = learner._reserve(2, 2)
        assert len(grown[1]) == 2 * 128
        assert capacity.call_args.args == (64, 30, 7, 2, 2)


def test_fresh_replay_ignores_counts_from_unused_slots() -> None:
    from array import array

    learner = ReplayedRelevance(1, largest=1)
    keys, counts, used = learner._fresh_classes(64)
    records = learner._record_arrays(1)
    for row, verdict, expected in ((0, True, [2, 0, 1, 0]), (9, False, [0, 1, 0, 2])):
        keys.fill(33)
        counts[::2] = 17
        counts[1::2] = 41
        used[0] = 64
        tallies = array("d", [-1] * 4)
        assert learner._native.relevance_replay(
            *records, keys, counts, used, 1, 1, 0.0, 1e-9, False, array("q", [row]),
            array("q", [0]), bytes([verdict]), array("q", [0, 9]), array("q", [0, 0]), tallies, True,
        ) == 0
        assert list(tallies) == expected
        assert used[0] == 2

    tallies = array("d", [-1] * 8)
    assert learner._native.relevance_replay(
        *records, keys, counts, used, 1, 1, 0.0, 1e-9, False, array("q", [0, 9]),
        array("q", [0, 0]), bytes([1, 0]), array("q", [0, 9, 0, 9]),
        array("q", [0, 0, 0, 0]), tallies, True, False, 2,
    ) == 0
    assert list(tallies) == [2, 0, 1, 0, 0, 1, 0, 2]
    assert used[0] == 2
    assert counts.sum() == 2


def test_shared_votes_distinguish_colliding_codes_after_growth() -> None:
    import numpy as np

    # Each pair has the same remainder under the class table modulus.
    largest = 2**63 - 1
    codes = [0, 2**31 - 1, largest, largest % (2**31 - 1)]
    learner = ReplayedRelevance(1, largest=2, values={code: code for code in codes})
    rows = np.array(codes, dtype=np.int64).reshape(-1, 1)
    for repeats in (1, 16):
        learner.judge_coded(np.tile(rows, (repeats, 1)), ["a"] * 4 * repeats, [True, False] * 2 * repeats)
        for index, code in enumerate(codes):
            row = (code,)
            expected = [1, 0] if index % 2 == 0 else [0, 1]
            assert learner.votes_many([(row, "a"), (row, "b")]).tolist() == [expected, [0, 0]]


def test_shared_queries_require_one_row_and_explicit_broadcast() -> None:
    from array import array

    learner = ReplayedRelevance(1, largest=1)
    observation = (0,)
    learner.judge(observation, "a", True)
    learner.judge(observation, "b", False)
    pairs = [(observation, "a"), (observation, "b"), (observation, "unknown")]
    expected = [[2, 0], [0, 2], [0, 0]]
    assert learner.votes_many(pairs).tolist() == expected
    assert learner.votes_many(pairs).tolist() == expected
    state = (*learner._records, *learner._classes, 1, 1, 0.0, 1e-9, False)
    asked = array("q", [0, 1, 2])
    answers = array("d", [-1] * 6)
    votes = learner._native.relevance_votes
    with pytest.raises(learner._native.EpisodeError):
        votes(*state, array("q", [0]), asked, answers)
    with pytest.raises(learner._native.EpisodeError):
        votes(*state, array("q", [0, 1]), asked, answers, True)
    assert list(answers) == [-1] * 6
    votes(*state, array("q", [0]), asked, answers, True)
    assert list(answers) == [2, 0, 0, 2, 0, 0]
    for _ in range(40):
        learner.judge(observation, "a", True)
    assert learner.votes_many(pairs).tolist() == expected


def test_replay_preserves_query_order_across_shared_and_changing_observations() -> None:
    learner = ReplayedRelevance(1, largest=1)
    first, second = (0,), (1,)
    learner.judge(first, "a", True)
    learner.judge(second, "a", False)
    learner.judge(first, "b", False)
    pairs = [(first, "a"), (first, "b"), (second, "a"), (first, "missing"), (first, "a")]
    assert learner.votes_many(pairs).tolist() == [[1, 0], [0, 2], [0, 1], [0, 0], [1, 0]]

    changing = [0]
    assert learner.votes(changing, "a") == (1, 0)
    changing[0] = 1
    assert learner.votes(changing, "a") == (0, 1)


def test_single_judgement_overflow_preserves_pending_rows() -> None:
    learner = ReplayedRelevance(2, largest=1, values={0: 0, 1: 1, 2: 1 << 70})
    learner.judge((0, 1), "first", True)
    with pytest.raises(OverflowError):
        learner.judge((0, 2), "discard", False)
    assert learner.judgements == 1
    assert learner._actions == {"first": 0}
    learner.judge((1, 0), "second", False)
    assert learner.votes((1, 0), "second") == (0.0, 3.0)
    assert learner.votes((0, 1), "first") == (3.0, 0.0)


def test_failed_coded_judgement_preserves_previous_batch_and_action_order() -> None:
    import numpy as np

    learner = ReplayedRelevance(2, largest=1, values={0: 0, 1: 1})
    learner.judge((0, 1), "first", True)
    rows = np.array([[1, 1], [0, 0]], dtype=np.int64)

    class InvalidAction:
        def __hash__(self) -> int:
            raise TypeError("cannot code this action")

    with pytest.raises(TypeError, match="cannot code"):
        learner.judge_coded(rows, ["discard", InvalidAction()], [True, False])
    assert learner.judgements == 1
    assert learner._actions == {"first": 0}
    assert learner.votes((0, 1), "first") == (3.0, 0.0)
    learner.judge_coded(rows[:, ::-1], ["second", "third"], [False, True])
    rows.fill(0)
    assert learner.votes((1, 1), "second") == (0.0, 3.0)
    assert learner.judgements == 3


def test_coded_judgements_with_no_components_preserve_verdict_order() -> None:
    import numpy as np

    learner = ReplayedRelevance(0, largest=0)
    learner.judge_coded(np.empty((0, 0)), [], [])
    learner.judge_coded(np.empty((2, 0)), ["first", "second"], [False, True])
    assert learner.votes((), "first") == (0.0, 1.0)
    assert learner.votes((), "second") == (1.0, 0.0)


@pytest.mark.parametrize("odds", [False, True])
def test_fresh_replay_initializes_only_after_the_whole_batch_fits(odds: bool) -> None:
    from array import array

    learner = ReplayedRelevance(1, largest=1, odds=odds)
    state = (*learner._fresh_records(1), *learner._fresh_classes(4))
    for part in state:
        part.fill(7)
    answers = array("d", [-1, -1])
    codes = array("q", [0])
    args = (*state, 1, 1, 0.0, 1e-9, odds, codes)
    replay = learner._native.relevance_replay
    assert replay(*args, array("q", [1]), b"\x01", codes, codes, answers, True) == 2
    assert all((part == 7).all() for part in state)
    assert list(answers) == [-1, -1]
    assert replay(*args, codes, b"\x01", codes, codes, answers, True) == 0
    assert list(answers) == [0 if odds else 2, 0]
    assert state[-1][0] == 2
    assert sum(state[-2]) == 2


def test_regrow_checks_table_geometry_and_occupancy_before_copying() -> None:
    learner = ReplayedRelevance(1, largest=1)
    old = learner._fresh_classes(4)
    old[0][:3] = [0, 0, -1]
    old[1][1] = 3
    old[2][0] = 1
    regrow = learner._native.relevance_regrow
    for source, destination in (
        (old, learner._fresh_classes(6)),
        ((*old[:2], old[2][:0]), learner._fresh_classes(8)),
        ((old[0], old[1][:-1], old[2]), learner._fresh_classes(8)),
        ((*old[:2], old[2] * 0), learner._fresh_classes(8)),
    ):
        before = [column.copy() for column in destination]
        with pytest.raises(learner._native.EpisodeError):
            regrow(1, *source, *destination)
        assert all((a == b).all() for a, b in zip(before, destination, strict=True))
    fresh = learner._fresh_classes(8)
    for column in fresh:
        column.fill(99)
    regrow(1, *old, *fresh)
    assert fresh[2][0] == 1
    assert sum(fresh[1]) == 3
    assert (fresh[0][::3] == 0).sum() == 1


def test_growth_replays_into_dirty_storage_and_preserves_old_table_on_rejection() -> None:
    from array import array

    learner = ReplayedRelevance(1, largest=1)
    records = learner._fresh_records(1)
    old = learner._fresh_classes(4)
    fresh = learner._fresh_classes(8)
    query = array("q", [0])
    tallies = array("d", [-1, -1])
    batch = (1, 1, 0.0, 1e-9, False, query, query, bytes([1]), query, query, tallies)
    assert learner._native.relevance_replay(*records, *old, *batch) == 0
    before = [part.copy() for part in (*records, *old)]
    grow = learner._native.relevance_grow_replay
    with pytest.raises(learner._native.EpisodeError):
        grow(*old, *records, *fresh, *batch[:-2], array("q"), tallies)
    assert list(tallies) == [2, 0]
    assert all((now == saved).all() for now, saved in zip((*records, *old), before, strict=True))
    for part in fresh:
        part.fill(99)
    assert grow(*old, *records, *fresh, *batch) == 0
    assert fresh[2][0] == old[2][0]
    assert list(tallies) == [2, 0]


@pytest.mark.parametrize("invalid", [-1, 0.5, 2**63])
def test_invalid_coded_readings_leave_pending_votes_replayable(invalid: int | float) -> None:
    import numpy as np

    learner = ReplayedRelevance(1, largest=1, values={0: 0, 1: 1})
    learner.judge_coded(np.array([[0]]), ["first"], [True])
    with pytest.raises(ValueError):
        learner.judge_coded(np.array([[invalid]]), ["discard"], [False])
    assert learner.judgements == 1
    assert learner._actions == {"first": 0}
    assert learner.votes((0,), "first") == (2.0, 0.0)
    learner.judge_coded(np.array([[1]], dtype=np.uint64), ["next"], [False])
    assert learner.votes((1,), "next") == (0.0, 2.0)


@pytest.mark.parametrize(("invalid", "dtype"), [(-1, "int64"), (2**63, "uint64")])
def test_masked_codes_cannot_poison_pending_replay(invalid: int, dtype: str) -> None:
    import numpy as np

    learner = ReplayedRelevance(1, largest=1, values={0: 0})
    learner.judge((0,), "first", True)
    rows = np.ma.array([[0], [invalid]], dtype=dtype, mask=[[False], [True]])
    with pytest.raises(ValueError):
        learner.judge_coded(rows, ["new", "discard"], [True, False])
    assert learner.judgements == 1
    assert learner._actions == {"first": 0}
    assert learner.votes((0,), "first") == (2.0, 0.0)


@pytest.mark.parametrize("dtype", ["int64", ">i8", "uint32"])
def test_coded_replay_snapshots_readings_before_action_callbacks(dtype: str) -> None:
    import numpy as np

    learner = ReplayedRelevance(1, largest=1, values={0: 0, 1: 1})
    rows = np.array([[0]], dtype=dtype)

    class Action:
        def __hash__(self) -> int:
            rows[0, 0] = 1
            return 0

    action = Action()
    learner.judge_coded(rows, [action], [True])
    assert rows[0, 0] == 1
    assert learner.votes((0,), action) == (2.0, 0.0)
    assert learner.votes((1,), action) == (1.0, 0.0)


@pytest.mark.parametrize("width", [0, 2])
def test_replay_keys_only_store_realizable_members_across_growth(width: int) -> None:
    import numpy as np

    learner = ReplayedRelevance(width, largest=64)
    reference = Relevance(width, largest=width, apart=True)
    rows = [tuple(range(start, start + width)) for start in range(65)]
    pairs = [(row, index % 2) for index, row in enumerate(rows)]
    for batch in (pairs[:1], pairs[1:]):
        for row, action in batch:
            reference.judge(row, action, action == 0)
            learner.judge(row, action, action == 0)
        expected = [reference.votes(*pair) for pair in pairs]
        np.testing.assert_array_equal(learner.votes_many(pairs), expected)
        keys, counts, _ = learner._classes
        assert keys.size == (2 + width) * (counts.size // 2)
        assert learner.largest == 64


@pytest.mark.parametrize(("width", "largest"), [(0, 0), (6, 0), (6, 3), (8, 8), (4, 9)])
def test_replay_class_keys_follow_cardinality_then_lexicographic_order(width: int, largest: int) -> None:
    learner = ReplayedRelevance(width, largest=largest)
    observation = tuple(range(width))
    learner.judge(observation, "first", True)
    learner.votes(observation, "first")
    keys, _, used = learner._classes
    limit = min(width, largest)
    expected = [subset for size in range(limit + 1) for subset in combinations(observation, size)]
    actual = sorted(tuple(key) for key in keys.reshape(-1, 2 + limit) if key[0] >= 0)
    assert used[0] == len(expected)
    assert actual == [(index, 0, *subset, *([-1] * (limit - len(subset)))) for index, subset in enumerate(expected)]


@pytest.mark.parametrize("odds", [False, True])
def test_replay_growth_preserves_published_records_and_initializes_new_actions(odds: bool) -> None:
    import numpy as np

    learner = ReplayedRelevance(2, largest=2, odds=odds)
    learner.judge((0, 1), "first", True)
    learner.judge((0, 1), "first", True)
    before = learner.votes((0, 1), "first")
    published = learner._records
    saved = [column.copy() for column in published]
    for action in range(32):
        learner.judge((1, 0), action, False)
    assert learner.votes((0, 1), "first") == before
    for old, snapshot, grown in zip(published, saved, learner._records, strict=True):
        assert not np.shares_memory(old, grown)
        np.testing.assert_array_equal(old, snapshot)
        np.testing.assert_array_equal(grown[:len(old)], snapshot)
    expected = Relevance(2, largest=2, apart=True, odds=odds)
    expected.judge((1, 0), 0, False)
    assert learner.votes((1, 0), 0) == expected.votes((1, 0), 0)


@pytest.mark.parametrize("shared", [True, False])
@pytest.mark.parametrize("width, steps", [(3, 25), (0, 8), (2, 0)])
@pytest.mark.parametrize("odds, keep", [(True, 0.0), (False, 0.5), (False, 0.0)])
def test_replay_histories_isolates_each_learner(shared: bool, width: int, steps: int, odds: bool, keep: float) -> None:
    import numpy as np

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
        np.testing.assert_allclose(actual[index], expected, rtol=1e-13)


def test_replay_histories_rejects_late_invalid_actions_before_writing() -> None:
    from array import array

    import numpy as np

    learner = ReplayedRelevance(1, largest=1)
    state = (*learner._fresh_records(1), *learner._fresh_classes(4))
    tallies = np.full(4, -1.0)
    for column in state:
        column.fill(7)
    zeros = array("q", [0, 0])
    inputs = (*state, 1, 1, 0.0, 1e-9, False, zeros, array("q", [0, 1]), bytes([1, 1]), zeros, zeros, tallies)
    replay = learner._native.relevance_replay
    assert replay(*inputs, True, True, 2) == 2
    for fresh, histories in [(False, 2), (True, 0), (True, 3)]:
        with pytest.raises(learner._native.EpisodeError):
            replay(*inputs, fresh, True, histories)
    assert all(np.all(column == 7) for column in state)
    assert np.all(tallies == -1)


def test_replay_histories_checks_actions_even_without_components() -> None:
    import numpy as np

    rows = np.empty((2, 1, 0), dtype=np.int64)
    good = np.ones((2, 1), dtype=np.bool_)
    asked = np.zeros((2, 1), dtype=np.int64)
    for action in [-1, 1]:
        with pytest.raises(ValueError):
            replay_histories(rows, np.array([[0], [action]]), good, rows, asked, action_count=1, largest=0)
    empty = replay_histories(rows, asked, good, rows[:, :0], asked[:, :0], action_count=1, largest=0)
    assert empty.shape == (2, 0, 2)


@pytest.mark.parametrize("dtype", ["u1", ">u2", "u4", ">u8"])
def test_unsigned_replay_snapshots_strided_rows_across_flushes(dtype: str) -> None:
    import numpy as np

    largest = min(np.iinfo(dtype).max, np.iinfo(np.int64).max)
    learner = ReplayedRelevance(1, largest=1, values={"high": largest, "low": 0})
    rows = np.array([[largest, 0], [0, largest]], dtype=dtype)
    questions = [(("high",), "pick"), (("low",), "pick")]
    learner.judge_coded(rows[:, :1], ["pick", "pick"], [True, False])
    rows.fill(0)
    first = learner.votes_many(questions)
    np.testing.assert_array_equal(first, [[1, 0], [0, 1]])
    learner.judge_coded(rows[:1, :1], ["pick"], [True])
    np.testing.assert_array_equal(learner.votes_many(questions), np.zeros((2, 2)))
    np.testing.assert_array_equal(first, [[1, 0], [0, 1]])


def test_native_replay_selection_preserves_majorities_and_guess_order() -> None:
    from array import array

    native = ReplayedRelevance(0, largest=0)._native
    for votes, count, indices in [
        ([1, 0, 5, 2, 4, 1], 0, [1]),
        ([0, 1, 2, 2, 0, 0], 2, [1, 2]),
        ([0, 1, 0, 2, 1, 2], 3, [0, 1, 2]),
    ]:
        options = array("q", [-1]) * 3
        assert native.relevance_options(array("d", votes), options) == count
        assert list(options[:len(indices)]) == indices
        assert list(options[len(indices):]) == [-1] * (3 - len(indices))
    for flags in product((0, 1), repeat=7):
        votes = array("d", (value for flag in flags for value in (0, flag)))
        options = array("q", [-1]) * len(flags)
        expected = [index for index, flag in enumerate(flags) if not flag] or list(range(len(flags)))
        assert native.relevance_options(votes, options) == len(expected)
        assert list(options) == expected + [-1] * (len(flags) - len(expected))
    for length, capacity in [(0, 0), (3, 1), (4, 1), (2, 2)]:
        options = array("q", [-1]) * capacity
        with pytest.raises(native.EpisodeError):
            native.relevance_options(array("d", [1]) * length, options)
        assert list(options) == [-1] * capacity


def test_replay_draws_even_for_a_single_neutral_guess_but_never_for_a_majority() -> None:
    learner = ReplayedRelevance(0, largest=0)
    learner.judge((), 0, False)
    actual, expected = Random(1), Random(1)
    pairs = [((), 0), ((), 1)]
    assert learner.choose(pairs, actual) == expected.choice([1])
    learner.judge((), 1, True)
    assert learner.choose(pairs, actual) == 1
    assert actual.getstate() == expected.getstate()
    previous = learner._classes
    for _ in range(128):
        learner.judge((), 1, False)
    assert learner.choose(pairs, actual) == expected.choice([1])
    assert learner._classes is not previous
    assert actual.getstate() == expected.getstate()


def test_replay_keeps_coded_batches_and_scalar_judgements_in_order() -> None:
    import numpy as np

    learner = ReplayedRelevance(1, largest=1, values={0: 0, 1: 1})
    reference = Relevance(1, largest=1, apart=True)
    for round_number in range(2):
        for labels in (["a", "b"], ["c", "a"]):
            rows = np.array([[round_number], [1 - round_number]])
            flags = [True, False]
            learner.judge_coded(rows, labels, flags)
            for row, label, flag in zip(rows, labels, flags, strict=True):
                reference.judge(tuple(row), label, flag)
            learner.judge((1,), "b", False)
            reference.judge((1,), "b", False)
            rows.fill(0)
            flags.reverse()
        pairs = [((value,), action) for value in (0, 1) for action in "abc"]
        np.testing.assert_allclose(learner.votes_many(pairs), [reference.votes(*pair) for pair in pairs])


@pytest.mark.parametrize("short", range(10))
def test_record_expansion_rejects_misaligned_columns_before_writing(short: int) -> None:
    import numpy as np

    learner = ReplayedRelevance(2, largest=2)
    fresh = learner._record_arrays(3)
    previous = learner._fresh_records(2)
    for column in fresh:
        column.fill(7)
    columns = [*fresh, *previous]
    columns[short] = columns[short][:-1]
    with pytest.raises(learner._native.EpisodeError):
        learner._native.relevance_expand_records(*columns[:5], False, *columns[5:])
    for column in fresh:
        assert np.all(column == 7)


def test_record_expansion_rejects_shrinking_before_writing() -> None:
    import numpy as np

    learner = ReplayedRelevance(2, largest=2)
    fresh = learner._record_arrays(1)
    for column in fresh:
        column.fill(7)
    with pytest.raises(learner._native.EpisodeError):
        learner._native.relevance_expand_records(*fresh, False, *learner._fresh_records(2))
    for column in fresh:
        assert np.all(column == 7)
