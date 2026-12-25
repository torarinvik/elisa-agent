"""Run the native test program of learners that find out what to look at, without Python in the process, and compare its steps with
those of the learner for Python callers in the same world."""

import os
import subprocess
from pathlib import Path
from struct import iter_unpack

import pytest
from inquiry_world import SplitMixGuesses, read, world_good, world_reading

from nca import native
from nca.learning.inquiry import Inquiry

STEPS = 150


def steps(seed: int, settings: dict[str, object]) -> list[tuple[int, int]]:
    inquiry = Inquiry(range(6), read, coded=True, **settings)  # type: ignore[arg-type]
    guesses, taken = SplitMixGuesses(seed), []
    for step in range(STEPS):
        offers = [(tuple(world_reading(step, offer, probe) for probe in range(6)), offer) for offer in range(3)]
        chosen = inquiry.choose(offers, guesses)
        good = world_good(step, chosen)
        inquiry.judge(offers[chosen][0], chosen, good)
        taken.append((chosen, int(good)))
    return taken


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_a_program_learns_as_a_python_caller_does(tmp_path: Path, level: str) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    program = tmp_path / "inquirers"
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", program, Path(__file__).with_name("inquirers.elisa")],
                   check=True, timeout=120)
    finished = subprocess.run([program], stdout=subprocess.PIPE, timeout=20)
    assert finished.returncode == 0
    found = list(iter_unpack("qq", finished.stdout))
    settings: tuple[dict[str, object], ...] = ({"largest": 1}, {"largest": 2, "price": .5, "limit": 2, "pairs": True, "coarsest": True})
    wanted = [step for rule in settings for seed in range(5) for step in steps(seed, rule)]
    assert found == wanted
