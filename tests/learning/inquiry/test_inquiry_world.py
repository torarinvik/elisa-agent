import os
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
