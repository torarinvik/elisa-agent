"""Run the native test program of working memories, in one process after another, and stop it while it writes."""

import os
import random
import signal
import subprocess
import time
from pathlib import Path

import pytest

from nca import native


@pytest.fixture(scope="module", params=("-O0", "-O2"))
def program(request: pytest.FixtureRequest, tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path_factory.mktemp("working") / "working"
    subprocess.run([compiler, *native.compile_flags(), request.param, "-emit", "exe", "-o", built,
                    Path(__file__).with_name("working.elisa")], check=True, timeout=120)
    return built


def test_a_memory_of_an_elisa_program_goes_on_in_another_process(program: Path, tmp_path: Path) -> None:
    store = tmp_path / "store"
    assert subprocess.run([program, store], timeout=60).returncode == 0
    assert subprocess.run([program, store, "again"], timeout=60).returncode == 0
    assert subprocess.run([program, store], timeout=60).returncode == 1  # The store is there and is not made again.


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_a_program_tries_its_own_rule_for_keeping_pages(tmp_path: Path, level: str) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path / "tried_rules"
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", built,
                    Path(__file__).with_name("tried_rules.elisa")], check=True, timeout=120)
    assert subprocess.run([built, tmp_path / "store"], timeout=60).returncode == 0


def test_a_memory_that_is_stopped_while_it_writes_has_whole_steps(program: Path, tmp_path: Path) -> None:
    store = tmp_path / "store"
    chance = random.Random(5)
    for _ in range(6):
        writer = subprocess.Popen([program, store, "write"])
        time.sleep(0.3 + chance.random() / 5)
        writer.send_signal(signal.SIGKILL)
        assert writer.wait(timeout=20) == -signal.SIGKILL
        assert subprocess.run([program, store, "check"], timeout=60).returncode == 0
