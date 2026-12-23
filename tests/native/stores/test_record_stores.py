"""Run the native test program of record stores, alone and in several processes at once."""

import os
import subprocess
from pathlib import Path

import pytest

from nca import native


@pytest.fixture(scope="module")
def program(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path_factory.mktemp("records") / "records"
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", built,
                    Path(__file__).with_name("records.elisa")], check=True, timeout=120)
    return built


def test_records_of_an_elisa_program(program: Path, tmp_path: Path) -> None:
    store = tmp_path / "store"
    for exit_code in (0, 80):  # A second run finds the store there and makes no other.
        assert subprocess.run([program, store], timeout=60).returncode == exit_code


def test_writers_at_once_lose_nothing(program: Path, tmp_path: Path) -> None:
    store = tmp_path / "store"
    assert subprocess.run([program, store], timeout=60).returncode == 0
    letters = "abcdefgh"
    writers = [subprocess.Popen([program, store, "add", letter]) for letter in letters]
    assert [writer.wait(timeout=60) for writer in writers] == [0] * len(letters)
    assert subprocess.run([program, store, "has", letters], timeout=60).returncode == 0
