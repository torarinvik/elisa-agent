import os
import subprocess
from collections.abc import Sequence
from pathlib import Path
from random import Random

import pytest

from nca import native
from nca.learning.inquiry import Inquiry, World

Situation = tuple[int, ...]


def read(situation: Situation, probe: int) -> int:
    return situation[probe]


MASK = (1 << 64) - 1


def mixed(state: int) -> int:
    """SplitMix64's finaliser, as the native learner and tests/learning/inquiry/inquiry_world.elisa compute it."""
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


def test_indexed_inquiry_retains_state_without_python(tmp_path: Path) -> None:
    compiler = os.environ.get("ELISA_STAGE1")
    if compiler is None:
        pytest.skip("set ELISA_STAGE1 to build the standalone inquiry session")
    source = Path(__file__).with_name("indexed_inquiry.elisa")
    program = tmp_path / "indexed_inquiry"
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", program, source],
                   check=True, timeout=20)
    subprocess.run([program], check=True, timeout=5)


@pytest.fixture(scope="module")
def world(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The test world in tests/learning/inquiry/inquiry_world.elisa, built with the compiler the environment names."""
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build the test world")
    built = tmp_path_factory.mktemp("world") / "inquiry_world.so"
    native.build_expert(Path(compiler), Path(__file__).with_name("inquiry_world.elisa"), Path(runtime), built)
    return built


@pytest.mark.parametrize(("largest", "price", "limit"), [(1, 1.0, None), (2, 1.0, None), (2, 0.5, 2), (3, 2.0, None), (64, 1.0, 2)])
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


@pytest.mark.parametrize("shared", [True, False])
@pytest.mark.parametrize("width, steps", [(0, 0), (0, 4), (3, 32)])
def test_history_selection_matches_separate_inquiries(shared: bool, width: int, steps: int) -> None:
    import numpy as np

    from nca.learning.relevance import Relevance, replay_histories

    rng = np.random.default_rng(822)
    seeds = np.array([-1, 0, 1, 2, 2**63 - 1, -(2**63)], dtype=np.int64)[::-1]
    seeds.flags.writeable = False
    rows = rng.integers(3, size=(len(seeds), steps, width))
    actions = rng.integers(3, size=rows.shape[:2])
    good = rng.integers(2, size=actions.shape, dtype=np.bool_)
    asked = np.tile(np.array([2, 1, 0, 1, 3]), (len(seeds), 1))
    queries = rng.integers(3, size=(len(seeds), width) if shared else (*asked.shape, width))
    expected = []
    for index, seed in enumerate(seeds.tolist()):
        reference = Relevance(width, largest=2, apart=True, odds=True)
        for row, action, verdict in zip(rows[index], actions[index], good[index], strict=True):
            reference.judge(tuple(row), int(action), bool(verdict))
        pairs = [(tuple(queries[index] if shared else queries[index, i]), int(action))
                 for i, action in enumerate(asked[index])]
        expected.append(reference.choose(pairs, SplitMixGuesses(seed)))
    actual = replay_histories(rows, actions, good, queries, asked, action_count=3, largest=2,
                              odds=True, choice_seeds=seeds)
    np.testing.assert_array_equal(actual, expected)
    assert not np.shares_memory(actual, seeds)


def test_batched_choice_validates_late_actions_before_overwriting_seeds() -> None:
    import numpy as np

    from nca.learning.relevance import ReplayedRelevance

    learner = ReplayedRelevance(0, largest=0)
    seeds = np.array([42, 61], dtype=np.int64)
    empty = np.empty(0, dtype=np.int64)
    scratch = np.full(2, -1.)
    status = learner._native.relevance_choices(
        *learner._fresh_records(1), *learner._fresh_classes(4), 0, 0, 0., 1e-9, False,
        empty, np.array([0, 1]), bytes([1, 0]), empty, np.array([0, 0]), scratch, seeds, True)
    assert status == 2
    assert seeds.tolist() == [42, 61]
    assert scratch.tolist() == [-1., -1.]


def test_history_choices_require_questions_and_one_int64_seed_per_history() -> None:
    import numpy as np

    from nca.learning.relevance import replay_histories

    rows = np.empty((2, 0, 0), dtype=np.int64)
    actions = np.empty((2, 0), dtype=np.int64)
    queries = np.empty((2, 0), dtype=np.int64)
    asked = np.zeros((2, 1), dtype=np.int64)
    inputs = rows, actions, actions.astype(bool), queries
    with pytest.raises(ValueError, match="questions"):
        replay_histories(*inputs, actions, action_count=1, largest=0, choice_seeds=np.arange(2))
    with pytest.raises(ValueError, match="seed"):
        replay_histories(*inputs, asked, action_count=1, largest=0, choice_seeds=np.arange(3))
    with pytest.raises(TypeError, match="int64"):
        replay_histories(*inputs, asked, action_count=1, largest=0, choice_seeds=np.arange(2, dtype=float))


def test_replay_reads_noncanonical_boolean_storage_without_mutating_it() -> None:
    from array import array

    import numpy as np

    from nca.learning.relevance import ReplayedRelevance, replay_histories

    raw = np.array([[2, 255, 0], [0, 7, 1]], dtype=np.uint8)
    raw.flags.writeable = False
    good = raw.view(np.bool_)
    actions = np.tile(np.arange(3, dtype=np.int64), (2, 1))
    rows = np.empty((2, 3, 0), dtype=np.int64)
    for verdicts in (good, good[:, ::-1]):
        votes = replay_histories(rows, actions, verdicts, rows, actions, action_count=3, largest=0)
        np.testing.assert_array_equal(votes[:, :, 0], verdicts.astype(float))
        np.testing.assert_array_equal(votes[:, :, 1], ~verdicts)
    learner = ReplayedRelevance(0, largest=0)
    learner._append_columns(array("q"), actions[0], good[0], [0, 1, 2])
    assert learner.votes_many([((), i) for i in range(3)]).tolist() == [[1, 0], [1, 0], [0, 1]]


def test_negative_query_in_final_history_prevents_native_publication() -> None:
    import numpy as np

    from nca.learning.relevance import ReplayedRelevance, replay_histories

    learner = ReplayedRelevance(1, largest=1)
    rows = np.zeros((2, 1, 1), dtype=np.int64)
    actions = np.zeros((2, 1), dtype=np.int64)
    queries = np.array([[0], [-1]], dtype=np.int64)
    with pytest.raises(ValueError):
        replay_histories(rows, actions, np.ones_like(actions, dtype=bool), queries, actions,
                         action_count=1, largest=1)
    state = (*learner._fresh_records(1), *learner._fresh_classes(8))
    before = [column.copy() for column in state]
    tallies = np.full(4, -1.)
    with pytest.raises(learner._native.EpisodeError):
        learner._native.relevance_replay(*state, 1, 1, 0., 1e-9, False, rows.ravel(), actions.ravel(),
                                         bytes([1, 1]), queries.ravel(), actions.ravel(), tallies, True, True, 2)
    for column, saved in zip(state, before, strict=True):
        np.testing.assert_array_equal(column, saved)
    assert tallies.tolist() == [-1.] * 4


def test_replay_checks_each_observed_width_before_encoding() -> None:
    from nca.learning.relevance import ReplayedRelevance

    class ChangingRow(list[int]):
        def __len__(self) -> int:
            return 2

    learner = ReplayedRelevance(2, largest=1)
    learner.judge((1, 2), "a", True)
    before = learner._values.copy()
    short, long = ChangingRow([3]), ChangingRow([4, 5, 6])
    with pytest.raises(ValueError, match="2 components"):
        learner.judge(short, "b", False)
    # The two actual row lengths still add up to the expected buffer size.
    with pytest.raises(ValueError, match="2 components"):
        learner.votes_many([(short, "a"), (long, "b")])
    assert learner.judgements == 1
    assert learner._values == before
    assert learner.votes_many([([1, 2], "a")]).tolist() == learner.votes_many([((1, 2), "a")]).tolist()
