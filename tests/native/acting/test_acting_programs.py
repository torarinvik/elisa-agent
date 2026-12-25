"""Run the native test programs of acting in worlds that the program gives, without Python in the process, and compare what they
find with the same written in Python."""

import math
import os
import subprocess
from collections.abc import Iterator
from pathlib import Path
from struct import iter_unpack

import acting_reference as reference
import pytest

from nca import native

HERE = Path(__file__).parent
LEVELS = ("-O0", "-O2")


def built(source: str, level: str, folder: Path) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", folder / source, HERE / f"{source}.elisa"],
                   check=True, timeout=120)
    return folder / source


def led(number: int, states: int, state: int, action: int) -> dict[int, float]:
    first, second = (3 * state + 2 * action + number) % states, (state + action + 1) % states
    chance = (1 + (state + 2 * action + number) % 4) / 5
    return {first: 1.} if first == second else {first: chance, second: 1. - chance}


def expected(number: int) -> Iterator[list[float]]:
    """What `worlds.elisa` finds in a world, question after question."""
    states, moves, goals = 3 + number % 5, tuple(range(1 + number % 3)), range(3)

    def model(state: int, action: int) -> dict[int, float]:
        return led(number, states, state, action)

    def value(goal: int, state: int) -> float:
        return (5 * goal + 3 * state + number) % 7 / 7 - .3

    for goal in goals:
        ahead = reference.Plans(moves, model, lambda state, goal=goal: value(goal, state), along=number % 2 == 1)
        yield [ahead.worth(0, 4), float(ahead.action(0, 4))]
    yield [float(state) for state in sorted(reference.reachable(0, moves, model, 2))]

    priors = {0: .2, 1: .5, 2: .3}
    watching = reference.Watching(priors, moves, model, value, sureness=2.5, along=number % 2 == 0)
    for step in range(4):
        watching.seen(step % states, step % len(moves), 4 - step)
    weights = list(watching.weights().values())
    yield weights
    yield list(watching.expected(1, 2).values())
    yield list(priors.values())
    yield weights

    choice = reference.meaningful_choice(
        0, moves, {0: 1., 1: 2., 2: .5}, value, 3, alone=model, among=lambda state, action: model(state, action + 1),
        held=lambda state, action: led(number + 1, states, state, action), default=len(moves))
    yield [choice.count, choice.best, choice.reach, choice.understood, choice.free, choice.default]

    passed, taken = [place * 2 % states for place in range(7)], [place * place % len(moves) for place in range(6)]
    paths = [(passed[:5], taken[:4]), (passed[4:7], taken[4:6])]
    learner = reference.MaximumEntropy(moves, model, lambda state: [value(goal, state) for goal in goals], spread=2.)
    cares = learner.fit(paths, rounds=5)
    yield cares
    yield learner.gradient(cares, paths)
    yield [learner.likelihood(cares, paths)]
    yield list(learner.policy(cares)(0, 3).values())
    yield learner.expected_features(cares, 0, 3)


@pytest.mark.parametrize("level", LEVELS)
def test_worlds_match_the_reference(tmp_path: Path, level: str) -> None:
    finished = subprocess.run([built("worlds", level, tmp_path)], stdout=subprocess.PIPE, timeout=20)
    assert finished.returncode == 0
    found = iter([number for number, in iter_unpack("d", finished.stdout)])
    for number in range(24):
        for place, wanted in enumerate(expected(number)):
            read = [next(found) for _ in wanted]
            # The states that can be reached come in the order met.
            assert (sorted(read) if place == 3 else read) == pytest.approx(wanted, abs=1e-9), (number, place)
    assert next(found, math.inf) == math.inf


@pytest.mark.parametrize("level", LEVELS)
@pytest.mark.parametrize("source", ("corridors", "depths", "doors", "maze"))
def test_program(tmp_path: Path, source: str, level: str) -> None:
    assert subprocess.run([built(source, level, tmp_path)], timeout=20).returncode == 0
