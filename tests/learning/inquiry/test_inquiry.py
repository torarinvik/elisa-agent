import pickle
from random import Random
from typing import cast

import numpy as np
import pytest

from nca.learning.inquiry import (
    IndexedInquiryScheduleError, IndexedInquirySession, Inquiry, InquiryActionCatalog, replay_indexed_inquiry,
)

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


@pytest.mark.parametrize("view", [[], [2, 0]])
@pytest.mark.parametrize("pivot", [False, True])
def test_column_replay_matches_individual_judgements_across_frames(view: list[int], pivot: bool) -> None:
    from nca.learning.relevance import ReplayedRelevance

    learner = Inquiry(range(3), lambda row, probe: row[probe], largest=2, keep=0.9, turns=[(1, 2, 0), (2, 0, 1)])
    learner.view = view
    learner.frames = {"left": ("shared", 1), "right": ("shared", 2)}
    learner.same = {"shared": (1, 2)}
    if pivot:
        learner.pivot = {"shared": 1}
    rng = Random(712)
    for index in range(64):
        learner._recorded(tuple(rng.randrange(3) for _ in range(3)), ("left", "right", "other")[index % 3],
                          rng.choice([True, False]))
    reference = ReplayedRelevance(len(view), largest=2, keep=0.9, values=learner._names.copy())
    for (row, action, good), codes in zip(learner.cases, learner._codes, strict=True):
        reference.judge(learner._first(row, codes, action), learner.frame(action)[0], good)
    learner._learn()
    pairs = [(tuple(row[i] for i in view), group) for row, _, _ in learner.cases for group in ("shared", "other")]
    np.testing.assert_array_equal(learner._relevance.votes_many(pairs), reference.votes_many(pairs))


@pytest.mark.parametrize("turned", [False, True])
def test_history_growth_preserves_old_views_and_aligns_only_new_rows(turned: bool) -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, coded=True, turns=[(1, 0)])
    if turned:
        learner.frames = {"b": ("a", 1)}
    for index in range(63):
        learner._recorded((index, index + 1), "a", True)
    before = learner._plain()
    for index in range(63, 67):
        learner._recorded((index, index + 1), "b", False)
        readings, actions, good, groups = learner._plain()
        assert readings[-1].tolist() == ([index + 1, index] if turned else [index, index + 1])
        assert groups == (["a"] if turned else ["a", "b"])
        assert actions[-1] == (0 if turned else 1)
        assert good.tolist() == [True] * 63 + [False] * (index - 62)
        np.testing.assert_array_equal(readings[:63], before[0])
    assert before[0].shape == (63, 2) and before[3] == ["a"]
    assert not np.shares_memory(before[0], readings)


@pytest.mark.parametrize(("turns", "chosen"), [
    ([0, 1], [0, 1]), ([0, 1], [0, -1]), ([0, 2], [0, 0]), ([1], [0, 0]), ([1, 0], [0]),
])
def test_invalid_turns_leave_all_destination_rows_untouched(turns: list[int], chosen: list[int]) -> None:
    from nca import native

    episodes = native.load("episodes")
    assert episodes is not None
    destination = np.full(4, -1, dtype=np.int64)
    with pytest.raises(episodes.EpisodeError):
        episodes.apply_turns(np.arange(4), 2, np.array(turns), np.array(chosen), destination)
    assert destination.tolist() == [-1] * 4


@pytest.mark.parametrize("flush", [True, False])
def test_stable_view_appends_coded_rows_after_single_judgements(flush: bool) -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, limit=1, coded=True, price=0.1)
    scalar = Inquiry(range(2), lambda row, probe: row[probe], largest=1, limit=1, coded=True, price=0.1)
    for target in (learner, scalar):
        target.judge((0, 0), "old", True)
        target.judge((1, 0), "old", False)
        assert target.view == [0]
        if flush:
            target._relevance.votes((0,), "old")
        target.judge((0, 1), "middle", True)
    rows = np.array([[1, 0], [1, 1], [0, 0]], dtype=np.int32)[:, ::-1]
    actions = ["old", "new", "new"]
    good = [True, False, True]
    for row, action, verdict in zip(rows.tolist(), actions, good, strict=True):
        scalar.judge(row, action, verdict)
    learner.judge_rows(rows, actions, good)
    rows.fill(1)
    assert learner.cases == scalar.cases
    assert learner._relevance.judgements == learner.judgements == 6
    pairs = [((value,), action) for value in range(2) for action in ("old", "middle", "new")]
    np.testing.assert_array_equal(learner._relevance.votes_many(pairs), scalar._relevance.votes_many(pairs))


def test_empty_coded_batch_and_out_of_range_readings_leave_history_unchanged() -> None:
    learner = Inquiry([0], lambda row, probe: row[probe], largest=1, coded=True)
    learner.judge_rows(np.empty((0, 1), dtype=np.int64), [], [])
    with pytest.raises(ValueError, match="64-bit"):
        learner.judge_rows(np.array([[2**63]], dtype=np.uint64), ["a"], [True])
    assert learner.judgements == learner.studied == learner._relevance.judgements == 0


@pytest.mark.parametrize("first", ["cases", "_codes", "_good"])
def test_coded_history_materializes_live_lists_on_first_inspection(first: str) -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, coded=True)
    rows = np.array([[0, 1], [1, 0]], dtype=np.int32)
    verdicts = [True, False]
    learner.judge_rows(rows, [1, True], verdicts)
    verdicts.clear()
    rows.fill(0)
    learner.frames = {}
    learner.judge_rows(np.array([[1, 1]]), [2], [True])
    assert learner.judgements == 3
    assert not {"cases", "_codes", "_good"}.intersection(vars(learner))
    initial = getattr(learner, first)
    cases = learner.cases
    assert cases == [((0, 1), 1, True), ((1, 0), True, False), ((1, 1), 2, True)]
    assert cases[1][1] is True
    learner.judge_rows(np.array([[0, 0]]), ["new"], [False])
    assert learner.cases is cases and getattr(learner, first) is initial
    assert cases[-1] == ((0, 0), "new", False)
    assert all(type(case[2]) is bool for case in cases)
    assert all(type(flag) is bool for flag in learner._good)
    assert learner._codes == [[0, 1], [1, 0], [1, 1], [0, 0]]
    assert learner._good == [True, False, True, False]


def test_coded_history_pickle_preserves_votes_and_accepts_scalar_updates() -> None:
    from operator import getitem

    learner = Inquiry(range(2), getitem, largest=1, coded=True, price=0.1)
    learner.judge_rows(np.array([[0, 1], [1, 1]]), ["a", "a"], [True, False])
    assert "cases" not in vars(learner)
    restored = pickle.loads(pickle.dumps(learner))
    assert learner.cases == restored.cases
    for target in (learner, restored):
        target.judge((1, 0), "b", True)
    assert restored.cases == learner.cases
    for row, action, _ in restored.cases:
        assert restored.votes(row, action) == learner.votes(row, action)


@pytest.mark.parametrize("inspect", [False, True])
def test_rejected_coded_action_keeps_history_aligned(inspect: bool) -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, coded=True)
    learner.judge_rows(np.array([[0, 0]]), ["first"], [True])
    if inspect:
        assert len(learner.cases) == 1

    class InvalidAction:
        def __hash__(self) -> int:
            raise TypeError("invalid action")

    with pytest.raises(TypeError, match="invalid action"):
        learner.judge_rows(np.array([[0, 1], [1, 1]]), ["discard", InvalidAction()], [True, False])
    assert learner.judgements == learner._relevance.judgements == 1
    assert learner.studied == 2
    assert learner._plain()[3] == ["first"]
    learner.judge_rows(np.array([[1, 0]]), ["next"], [False])
    assert learner.cases == [((0, 0), "first", True), ((1, 0), "next", False)]
    assert learner._plain()[1].tolist() == [0, 1]
    assert learner.votes((1, 0), "next") == (0.0, 1.0)


def test_indexed_batches_defer_labels_and_keep_independent_catalogs() -> None:
    from operator import getitem

    catalog = InquiryActionCatalog(("left", "right", "unused"))
    indexed = Inquiry(range(2), getitem, largest=1, coded=True, price=.1)
    control = Inquiry(range(2), getitem, largest=1, coded=True, price=.1)
    rows = np.array([[0, 1], [1, 1], [0, 0], [1, 0]], dtype=np.int64)
    actions = np.array([1, 0, 1, 0], dtype=np.int64)
    good = np.array([True, False, False, True])
    for batch in (slice(0, 2), slice(2, 4)):
        indexed.judge_indexed_rows(rows[batch], actions[batch], good[batch], catalog=catalog)
        control.judge_rows(rows[batch], [catalog.actions[action] for action in actions[batch]], good[batch])
        assert indexed.judgements == control.judgements
        assert "cases" not in vars(indexed)
        assert indexed.view == control.view
        projected = rows[:, indexed.view]
        expected = [control.votes(row.tolist(), catalog.actions[action])
                    for row, action in zip(rows, actions, strict=True)]
        np.testing.assert_array_equal(indexed.votes_indexed_rows(projected, actions, catalog=catalog), expected)
        # Flushed queries use the same action numbering as incremental replay.
        np.testing.assert_array_equal(indexed.votes_indexed_rows(projected, actions, catalog=catalog), expected)
        np.testing.assert_array_equal(indexed.votes_indexed_rows(projected[::2], actions[::2], catalog=catalog),
                                      expected[::2])
        with pytest.raises(ValueError, match="action ID outside the inquiry catalog"):
            indexed.votes_indexed_rows(projected, actions + len(catalog.actions), catalog=catalog)
        for row, action in zip(rows, actions, strict=True):
            assert indexed.votes(row.tolist(), catalog.actions[action]) == control.votes(row.tolist(), catalog.actions[action])

    restored = pickle.loads(pickle.dumps(indexed))
    assert restored.cases == indexed.cases == control.cases
    assert restored.view == control.view
    assert restored.votes((0, 1), "right") == control.votes((0, 1), "right")
    np.testing.assert_array_equal(restored.votes_indexed_rows(projected, actions, catalog=catalog), expected)
    indexed.judge_rows(rows[:1], ["new"], good[:1])
    assert catalog.actions == ("left", "right", "unused")
    other = Inquiry(range(2), getitem, largest=1, coded=True, price=.1)
    with pytest.raises(ValueError, match="action IDs in the catalog"):
        other.judge_indexed_rows(rows[:1], np.array([3]), good[:1], catalog=catalog)
    assert other.judgements == 0


def test_rejected_indexed_append_preserves_the_prior_history() -> None:
    from operator import getitem

    catalog = InquiryActionCatalog(("a",))
    learner = Inquiry(range(2), getitem, largest=1, coded=True)
    rows, actions, good = np.array([[0, 0]]), np.array([0]), np.array([True])
    learner.judge_indexed_rows(rows, actions, good, catalog=catalog)
    with pytest.raises(ValueError, match="action IDs"):
        learner.judge_indexed_rows(rows, actions + 1, good, catalog=catalog)
    with pytest.raises(ValueError, match="nonnegative readings"):
        learner.judge_indexed_rows(rows - 1, actions, good, catalog=catalog)
    assert learner.judgements == learner._relevance.judgements == 1
    learner.judge_indexed_rows(rows + 1, actions, ~good, catalog=catalog)
    replacement = InquiryActionCatalog(("b",))
    learner.judge_indexed_rows(rows, actions, good, catalog=replacement)
    assert learner.cases == [((0, 0), "a", True), ((1, 1), "a", False), ((0, 0), "b", True)]


def test_rejected_indexed_growth_leaves_the_staged_tail_unpublished() -> None:
    from operator import getitem

    catalog = InquiryActionCatalog(("a",))
    learner = Inquiry(range(1), getitem, largest=1, coded=True)
    rows, actions, good = np.array([[0]]), np.array([0]), np.array([True])
    learner.judge_indexed_rows(rows, actions, good, catalog=catalog)
    counts = learner.judgements, learner.studied
    learner.price = float("nan")
    with pytest.raises(learner._relevance._native.EpisodeError):
        learner.judge_indexed_rows(rows + 1, actions, ~good, catalog=catalog)
    assert (learner.judgements, learner.studied) == counts
    assert learner.view == []
    learner.price = .1
    learner.judge_indexed_rows(rows + 2, actions, ~good, catalog=catalog)
    assert learner.cases == [((0,), "a", True), ((2,), "a", False)]


def test_replay_borrows_grown_history_and_flushes_before_scalar_judging() -> None:
    from operator import getitem

    catalog = InquiryActionCatalog(("a", "b"))
    indexed = Inquiry(range(3), getitem, largest=2, limit=2, coded=True)
    control = Inquiry(range(3), getitem, largest=2, limit=2, coded=True)
    for learner in (indexed, control):
        learner.view = [2, 0]
        learner._learn()
    random = np.random.default_rng(18)
    rows = random.integers(0, 3, (90, 3), dtype=np.int64)
    actions = random.integers(0, 2, len(rows), dtype=np.int64)
    good = rows[:, 2] == rows[:, 0]
    for batch in (slice(0, 8), slice(8, 82), slice(82, None)):
        indexed.judge_indexed_rows(rows[batch], actions[batch], good[batch], catalog=catalog)
        control.judge_rows(rows[batch], [catalog.actions[action] for action in actions[batch]], good[batch])
    for learner in (indexed, control):
        assert learner._relevance._projected is not None
        assert not learner._relevance._pending[0]
    indexed.judge((1, 0, 1), "c", True)
    control.judge((1, 0, 1), "c", True)
    assert indexed._relevance._projected is control._relevance._projected is None
    assert indexed.view == control.view == [2, 0]
    assert indexed.cases == control.cases
    for row, action in zip(rows.tolist(), actions, strict=True):
        assert indexed.votes(row, catalog.actions[action]) == control.votes(row, catalog.actions[action])


@pytest.mark.parametrize(("largest", "keep", "odds"), [(0, 0., False), (1, .6, False), (2, 0., True)])
def test_native_indexed_schedule_matches_incremental_inquiry(largest: int, keep: float, odds: bool) -> None:
    from operator import getitem

    random = np.random.default_rng(18)
    rows = random.integers(0, 3, (122, 4), dtype=np.int64)
    actions = np.repeat(np.arange(3, dtype=np.int64), [6, 30, 86])
    good = rows[:, 2] == 1
    ends = np.array([0, 6, 36, 36, len(rows)], dtype=np.int64)
    queries = random.integers(0, 3, (23, 4), dtype=np.int64)
    asked = random.integers(0, 3, len(queries), dtype=np.int64)
    query_ends = np.array([3, 8, 8, 13, len(queries)], dtype=np.int64)
    catalog = InquiryActionCatalog(range(3))
    settings = dict(largest=largest, keep=keep, odds=odds, price=.1, limit=3)
    reference = Inquiry(range(rows.shape[1]), getitem, coded=True, **settings)
    expected, lengths = [], []
    start, first = 0, 0
    for stop, last in zip(ends, query_ends, strict=True):
        reference.judge_indexed_rows(rows[start:stop], actions[start:stop], good[start:stop], catalog=catalog)
        expected.extend(reference.votes(row.tolist(), int(action))
                        for row, action in zip(queries[first:last], asked[first:last], strict=True))
        lengths.append(len(reference.view))
        start, first = stop, last

    replayed = replay_indexed_inquiry(rows, actions, good, ends, queries, asked, query_ends,
                                      action_count=3, **settings)
    np.testing.assert_array_equal(replayed.view, reference.view)
    np.testing.assert_array_equal(replayed.lengths, lengths)
    np.testing.assert_array_equal(replayed.votes, expected)
    with pytest.raises(ValueError, match="invalid indexed inquiry schedule"):
        replay_indexed_inquiry(rows, actions, good, ends[::-1], queries, asked, query_ends,
                               action_count=3, **settings)

    with IndexedInquirySession(rows.shape[1], action_count=3, **settings) as learner:
        before = learner.replay(rows[:36], actions[:36], good[:36], ends[:3],
                                queries[:8], asked[:8], query_ends[:3])
        after = learner.replay(rows[36:], actions[36:], good[36:], ends[3:] - 36,
                               queries[8:], asked[8:], query_ends[3:] - 8)
        np.testing.assert_array_equal(before.view, replayed.view[:replayed.lengths[2]])
        np.testing.assert_array_equal(before.lengths, replayed.lengths[:3])
        np.testing.assert_array_equal(before.votes, replayed.votes[:8])
        np.testing.assert_array_equal(after.view, replayed.view)
        np.testing.assert_array_equal(after.lengths, replayed.lengths[3:])
        np.testing.assert_array_equal(after.votes, replayed.votes[8:])


def test_retained_inquiry_accepts_prepared_columns_with_the_same_catalog() -> None:
    labels = ("first", ("second", 1))
    catalog = InquiryActionCatalog(labels)
    other = InquiryActionCatalog(labels[::-1])
    source = [labels[1], labels[0]]
    judged = catalog.prepare(source)
    asked = catalog.prepare(labels)
    source.reverse()
    with pytest.raises(KeyError):
        catalog.prepare(("unknown",))
    with pytest.raises(ValueError, match="an action count or an action catalog"):
        IndexedInquirySession(2, action_count=2, catalog=catalog, largest=1)

    rows = np.array([[1, 0], [0, 1]], dtype=np.int64)
    good = np.array([True, False])
    settings = dict(largest=1, price=.1, limit=1)
    with (IndexedInquirySession(2, catalog=catalog, **settings) as learner,
          IndexedInquirySession(2, action_count=2, **settings) as control):
        with pytest.raises(ValueError, match="the session's catalog"):
            learner.step(rows, judged, good, rows, other.prepare(labels))
        result = learner.step(rows, judged, good, rows, asked)
        expected = control.step(rows, np.array([1, 0]), good, rows, np.array([0, 1]))
        np.testing.assert_array_equal(result.view, expected.view)
        np.testing.assert_array_equal(result.votes, expected.votes)

        ends = np.array([0, 2])
        with pytest.raises(ValueError, match="the session's catalog"):
            learner.replay(rows, other.prepare(source), good, ends, rows, asked, ends)
        replayed = learner.replay(rows, judged, good, ends, rows, asked, ends)
        expected_replay = control.replay(rows, np.array([1, 0]), good, ends, rows, np.array([0, 1]), ends)
        np.testing.assert_array_equal(replayed.view, expected_replay.view)
        np.testing.assert_array_equal(replayed.lengths, expected_replay.lengths)
        np.testing.assert_array_equal(replayed.votes, expected_replay.votes)


@pytest.mark.parametrize("text_catalog", [False, True])
def test_bulk_catalog_encoding_preserves_label_order_and_failure(
    monkeypatch: pytest.MonkeyPatch, text_catalog: bool,
) -> None:
    from nca import native

    kernel = native.load("episodes")
    entry = "match_text_catalog_actions" if text_catalog else "encode_catalog_actions"
    encode = getattr(kernel, entry, None)
    if encode is None:
        pytest.skip("requires the bulk catalog encoder")
    calls = []
    lookups = []

    class Label:
        def __init__(self, text: str) -> None:
            self.text = text

        def __hash__(self) -> int:
            lookups.append(self.text)
            return hash(self.text)

        def __eq__(self, other: object) -> bool:
            return isinstance(other, str) and self.text == other

    def record(labels: tuple[object, ...], *arguments: object) -> bool:
        calls.append(len(labels))
        return encode(labels, *arguments)

    monkeypatch.setattr(kernel, entry, record)
    catalog = InquiryActionCatalog(("first", "second") if text_catalog else ("first", "second", 3))
    first, second, missing = map(Label, ("first", "second", "missing"))
    known = catalog.actions[0]
    with pytest.raises(KeyError) as caught:
        catalog.prepare((known, second, missing, first))
    assert caught.value.args[0] is missing
    assert lookups == ["second", "missing"]
    lookups.clear()
    prepared = catalog.prepare((known, second, first, second))
    assert calls == [4, 4]
    assert lookups == ["second", "first", "second"]
    np.testing.assert_array_equal(prepared._codes, [0, 1, 0, 1])
    assert not prepared._codes.flags.writeable

    lookups.clear()
    equal = "".join(("sec", "ond"))
    assert equal == catalog.actions[1] and equal is not catalog.actions[1]
    np.testing.assert_array_equal(catalog.prepare((known, equal, known))._codes, [0, 1, 0])
    assert not lookups


@pytest.mark.parametrize("limit", [0, 1, 7, None])
def test_replay_bounds_selected_storage_without_truncating_candidates(limit: int | None) -> None:
    rows = np.zeros((4, 5), dtype=np.int64)
    rows[1::2, -1] = 1
    actions = np.zeros(4, dtype=np.int64)
    ends = np.array([2, 4], dtype=np.int64)
    good = rows[:, -1] == 1
    with IndexedInquirySession(5, action_count=1, largest=1, limit=limit, price=.1) as session:
        retained = session.replay(rows, actions, good, ends, rows, actions, ends)
    standalone = replay_indexed_inquiry(rows, actions, good, ends, rows, actions, ends,
                                         action_count=1, largest=1, limit=limit, price=.1)
    for result in (retained, standalone):
        assert result.view.tolist() == ([] if limit == 0 else [4])
        assert result.lengths.tolist() == [len(result.view)] * 2
        if limit in (0, 1):
            assert result.view.flags.owndata
    np.testing.assert_array_equal(retained.votes, standalone.votes)


@pytest.mark.parametrize("capacity", [0, 1, 4])
def test_native_schedule_rejects_bad_probe_capacity_before_admission(capacity: int) -> None:
    rows = np.zeros((2, 3), dtype=np.int64)
    actions = np.zeros(2, dtype=np.int64)
    flags = np.ones(2, dtype=np.uint8)
    ends = np.array([1, 2], dtype=np.int64)
    lengths = np.full(2, 99, dtype=np.int64)
    votes = np.full((2, 2), -1.0)
    output = np.empty(capacity, dtype=np.int64)
    with IndexedInquirySession(3, action_count=1, largest=1, limit=2) as session:
        kernel = session._kernel
        columns = rows.ravel(), actions, flags, ends, rows.ravel(), actions, ends
        with pytest.raises(kernel.EpisodeError):
            kernel.replay_indexed_inquiry(*columns, 1, 3, 1, 0., False, 1., 2, output, lengths, votes.ravel())
        with pytest.raises(kernel.EpisodeError):
            kernel.replay_retained_inquiry(session._handle, *columns, output, lengths, votes.ravel())
        assert lengths.tolist() == [-1, -1]
        assert np.all(votes == -1.)
        empty = session.step(rows[:0], actions[:0], flags[:0].view(np.bool_), rows, actions)
        assert np.all(empty.votes == 0.)


@pytest.mark.parametrize("limit", [None, 2])
def test_retained_schedule_reports_and_preserves_only_the_completed_prefix(limit: int | None) -> None:
    rows = np.array([[0, 7], [1, 7], [2, np.iinfo(np.int64).max], [1, 7]], dtype=np.int64)
    actions = np.zeros(4, dtype=np.int64)
    good = np.array([True, False, True, True])
    queries = np.array([[0, 7], [1, 7]] * 3, dtype=np.int64)
    asked = np.zeros(len(queries), dtype=np.int64)
    ends, query_ends = np.array([2, 3, 4]), np.array([2, 4, 6])
    rows = np.pad(rows, ((0, 0), (0, 1)))
    queries = np.pad(queries, ((0, 0), (0, 1)))
    settings = dict(action_count=1, largest=1, price=.1, limit=limit)
    expected = replay_indexed_inquiry(rows[[0, 1, 3]], actions[:3], good[[0, 1, 3]], np.array([2, 3]),
                                      queries[:4], asked[:4], query_ends[:2], **settings)

    with IndexedInquirySession(rows.shape[1], **settings) as learner:
        # An invalid query in the last batch must prevent even the first admission.
        with pytest.raises(IndexedInquiryScheduleError) as malformed:
            learner.replay(rows, actions, good, ends, queries, asked + [0, 0, 0, 0, 0, 1], query_ends)
        assert malformed.value.completed is None

        with pytest.raises(IndexedInquiryScheduleError) as exhausted:
            learner.replay(rows, actions, good, ends, queries, asked, query_ends)
        prefix = exhausted.value.completed
        assert prefix is not None
        np.testing.assert_array_equal(prefix.view, expected.view[:expected.lengths[0]])
        np.testing.assert_array_equal(prefix.lengths, expected.lengths[:1])
        np.testing.assert_array_equal(prefix.votes, expected.votes[:2])

        resumed = learner.step(rows[3:], actions[3:], good[3:], queries[2:4], asked[2:4])
        np.testing.assert_array_equal(resumed.view, expected.view)
        np.testing.assert_array_equal(resumed.votes, expected.votes[2:])


def test_indexed_session_retains_native_state_and_returns_owned_results() -> None:
    from copy import copy
    from sys import getrefcount

    rng = np.random.default_rng(712)
    rows = rng.integers(0, 4, (143, 6), dtype=np.int64)
    actions = np.arange(len(rows), dtype=np.int64) % 3
    good = rows[:, 2] == 0
    queries = rng.integers(0, 4, (12, 6), dtype=np.int64)
    asked = np.arange(len(queries), dtype=np.int64) % 3
    ends, query_ends = np.array([9, 143]), np.array([6, 12])
    settings = dict(largest=1, action_count=3, limit=1, price=.1)
    expected = replay_indexed_inquiry(rows, actions, good, ends, queries, asked, query_ends, **settings)

    with IndexedInquirySession(rows.shape[1], **settings) as learner:
        # Counted outside the assertion, in which pytest holds the handle once more.
        holders = getrefcount(learner._handle)
        assert holders <= 2
        with pytest.raises(TypeError):
            copy(learner)
        first = learner.step(rows[:9], actions[:9], good[:9], queries[:6], asked[:6])
        np.testing.assert_array_equal(first.view, expected.view[:expected.lengths[0]])
        np.testing.assert_array_equal(first.votes, expected.votes[:6])
        first.view.fill(-1)
        first.votes.fill(-1)
        # An invalid query must be rejected before the supplied rows are admitted.
        with pytest.raises(ValueError, match="invalid indexed inquiry round"):
            learner.step(rows[9:], actions[9:], good[9:], queries[6:], asked[6:] + 3)
        second = learner.step(rows[9:], actions[9:], good[9:], queries[6:], asked[6:])
        np.testing.assert_array_equal(second.view, expected.view)
        np.testing.assert_array_equal(second.votes, expected.votes[6:])
        assert np.all(first.votes == -1)
        assert np.all(first.view == -1)

    learner.close()
    with pytest.raises(RuntimeError, match="closed"):
        learner.step(rows[:0], actions[:0], good[:0], queries[6:], asked[6:])


def test_packed_rounds_use_immediate_feedback_and_keep_independent_results() -> None:
    rng = np.random.default_rng(72)
    readings = rng.integers(0, 3, (48, 4), dtype=np.int64)
    actions = np.arange(48, dtype=np.int64) % 2
    questions = readings[::8]
    asked = actions[:6]
    settings = dict(largest=1, action_count=2, limit=1, price=.1)
    with IndexedInquirySession(4, **settings) as packed, IndexedInquirySession(4, **settings) as ordinary:
        previous = False
        for start in range(0, 48, 12):
            rows = readings[start:start + 12, ::-1]
            labels = actions[start:start + 12]
            good = (rows[:, 0] == 1) ^ previous
            expected = ordinary.step(rows, labels, good, questions, asked)
            view, votes = packed.step_packed(memoryview(rows.ravel()).toreadonly(), memoryview(labels),
                                             memoryview(good.view(np.uint8)), memoryview(questions.ravel()),
                                             memoryview(asked))
            np.testing.assert_array_equal(view, expected.view)
            np.testing.assert_array_equal(votes, expected.votes)
            previous = bool(votes[0, 0] > votes[0, 1])
            view.fill(-1)
            votes.fill(-1)
        empty = memoryview(actions[:0])
        assert packed.step_packed(empty, empty, memoryview(b""), empty, empty)[1].shape == (0, 2)
    with pytest.raises(RuntimeError, match="closed"):
        packed.step_packed(empty, empty, memoryview(b""), empty, empty)


def test_packed_round_rejects_bad_columns_before_learning() -> None:
    rows = memoryview(np.zeros(4, dtype=np.int64))
    actions = rows[:2]
    flags = memoryview(b"\x01\x01")
    with IndexedInquirySession(2, largest=1, action_count=1) as session:
        for column, bad, error in (
            (0, memoryview(np.zeros((2, 2), dtype=np.int64)), ValueError),
            (0, rows[::2], ValueError),
            (0, memoryview(np.zeros(4, dtype=np.int32)), TypeError),
            (1, actions[:1], ValueError),
            (2, memoryview(b"\x01\x02"), ValueError),
            (2, memoryview(np.ones(2, dtype=bool)), TypeError),
            (3, rows[:3], ValueError),
            (4, memoryview(np.array([0, 1], dtype=np.int64)), ValueError),
        ):
            columns = [rows, actions, flags, rows, actions]
            columns[column] = bad
            with pytest.raises(error):
                session.step_packed(*columns)
        _, votes = session.step_packed(rows[:0], actions[:0], flags[:0], rows, actions)
        np.testing.assert_array_equal(votes, np.zeros((2, 2)))


@pytest.mark.parametrize(("limit", "capacity"), [(0, 0), (1, 1), (5, 3), (-1, 3), (None, 3)])
def test_retained_probe_capacity_is_checked_before_admission(limit: int | None, capacity: int) -> None:
    rows = np.zeros((8, 3), dtype=np.int64)
    rows[1::2, 0] = 1
    actions = np.zeros(len(rows), dtype=np.int64)
    good = rows[:, 0] == 1
    votes = np.empty((1, 2))
    with IndexedInquirySession(3, action_count=1, largest=1, limit=limit, price=.1) as session:
        kernel = session._kernel
        for size in range(5):
            if capacity <= size <= 3:
                continue
            with pytest.raises(kernel.EpisodeError):
                kernel.step_retained_inquiry(session._handle, rows, actions, good.view(np.uint8),
                                             rows[:1], actions[:1], votes, np.empty(size, dtype=np.int64))
        empty = session.step(rows[:0], actions[:0], good[:0], rows[:1], actions[:1])
        np.testing.assert_array_equal(empty.votes, np.zeros((1, 2)))
        answer = session.step(rows, actions, good, rows[:1], actions[:1])
        assert answer.view.tolist() == ([0] if capacity else [])
        if capacity <= 1:
            assert answer.view.flags.owndata
        for size in range(capacity, 4):
            output = np.full(size, -1, dtype=np.int64)
            held = kernel.step_retained_inquiry(session._handle, rows[:0], actions[:0], good[:0].view(np.uint8),
                                                rows[:1], actions[:1], votes, output)
            np.testing.assert_array_equal(output[:held], answer.view)
            assert np.all(output[held:] == -1)


def test_a_closed_native_learner_rejects_every_retained_entry() -> None:
    from nca.learning.inquiry import IndexedInquirySession

    session = IndexedInquirySession(2, action_count=2, largest=1)
    kernel, handle = session._kernel, session._handle
    session.close()
    session.close()
    codes, verdicts = np.zeros(0, dtype=np.int64), np.zeros(0, dtype=np.uint8)
    ends, lengths = np.zeros(1, dtype=np.int64), np.zeros(1, dtype=np.int64)
    view, votes = np.zeros(2, dtype=np.int64), np.zeros(0, dtype=np.float64)
    # Closing moved the learner out of its object, so no native entry is reached.
    with pytest.raises(ValueError, match="no longer holds its value"):
        kernel.close_indexed_inquiry(handle)
    with pytest.raises(ValueError, match="no longer holds its value"):
        kernel.step_retained_inquiry(handle, codes, codes, verdicts, codes, codes, votes, view)
    with pytest.raises(ValueError, match="no longer holds its value"):
        kernel.replay_retained_inquiry(handle, codes, codes, verdicts, ends, codes, codes, ends, view, lengths, votes)
    assert lengths.tolist() == [0]
    with pytest.raises(TypeError, match="cannot create"):
        kernel.RetainedInquiry()


def test_packed_verdicts_are_snapshotted_before_label_callbacks() -> None:
    from unittest.mock import patch

    from nca import native

    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, coded=True)
    flags = np.array([True, False, False, True])
    verdicts = flags[::2]
    readings = np.array([[0, 1], [1, 1]], dtype=np.int64)

    class MutatingAction(str):
        def __hash__(self) -> int:
            flags[::2] = [False, True]
            readings[:, 0] = 2
            return super().__hash__()

    kernel = native.load("episodes")
    assert kernel is not None
    with patch.object(kernel, "stage_typed_judgements", wraps=kernel.stage_typed_judgements) as packed:
        learner.judge_rows(readings, [MutatingAction("a"), "a"], verdicts)
        assert packed.call_count == 1
    assert verdicts.tolist() == [False, True]
    assert learner._plain()[2].tolist() == [True, False]
    assert [case[0] for case in learner.cases] == [(0, 1), (1, 1)]
    assert [case[2] for case in learner.cases] == [True, False]


def test_typed_staging_rejects_negative_readings_before_hashing_labels() -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, coded=True)
    learner.judge_rows(np.array([[0, 1]], dtype=np.int64), ["first"], np.array([True]))

    class UntouchedAction:
        def __hash__(self) -> int:
            raise AssertionError("action inspected before readings were checked")

    with pytest.raises(ValueError, match="reads non-negative integers"):
        learner.judge_rows(np.array([[1, 0], [2, -1]], dtype=np.int64),
                           [UntouchedAction(), "last"], np.array([True, False]))
    assert learner.judgements == 1
    assert learner._plain()[3] == ["first"]
    learner.judge_rows(np.array([[3, 0]], dtype=np.int64), ["next"], np.array([False]))
    assert learner.cases == [((0, 1), "first", True), ((3, 0), "next", False)]


def test_rejected_verdict_does_not_publish_rows_or_number_actions() -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, coded=True)
    learner.judge_rows(np.array([[0, 1]]), ["first"], [True])
    previous = learner._plain()

    class InvalidVerdict:
        def __bool__(self) -> bool:
            raise TypeError("invalid verdict")

    class UntouchedAction:
        def __hash__(self) -> int:
            raise AssertionError("action inspected before verdict conversion finished")

    invalid = cast(bool, InvalidVerdict())
    with pytest.raises(TypeError, match="invalid verdict"):
        learner.judge_rows(np.array([[1, 0], [1, 1]]), [UntouchedAction(), "next"], [True, invalid])
    assert learner.judgements == learner._relevance.judgements == 1
    assert learner._plain()[3] == ["first"]
    learner.judge_rows(np.array([[1, 0]]), ["next"], [False])
    assert learner._plain()[1].tolist() == [0, 1]
    assert learner._plain()[2].tolist() == [True, False]
    assert previous[2].tolist() == [True]


def test_judgement_packing_checks_lengths_before_writing() -> None:
    from nca import native

    episodes = native.load("episodes")
    assert episodes is not None
    actions = np.full(2, -1, dtype=np.int64)
    good = np.full(2, 9, dtype=np.uint8)
    for labels, flags in [(("a",), (True, True)), (("a", "b"), (True,))]:
        assert not episodes.pack_judgements(labels, flags, {}, actions, good)
    assert not episodes.pack_judgements(("a", "b"), (True, True), {}, actions, good[:1])
    assert not episodes.pack_typed_judgements(("a",), b"31", {}, actions, good)
    assert not episodes.pack_typed_judgements(("a", "b"), b"1", {}, actions, good)
    assert not episodes.pack_typed_judgements(("a", "b"), b"31", {}, actions, good[:1])
    assert actions.tolist() == [-1, -1]
    assert good.tolist() == [9, 9]
    assert episodes.pack_typed_judgements(("a", "b"), bytes([255, 0]), {"a": 0, "b": 1}, actions, good)
    assert actions.tolist() == [0, 1]
    assert good.tolist() == [1, 0]
