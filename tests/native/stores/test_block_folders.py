"""Folders of blocks and parts that a native program writes without Python, and that Python then opens."""

import os
import subprocess
from pathlib import Path

import numpy as np
import pytest
from watched_files import watched

from nca import native
from nca.memory.blocks import BlockLibrary, KeyIndex, PartStore

HERE = Path(__file__).parent


def save(held: object, path: Path) -> None:
    assert isinstance(held, bytes)
    path.write_bytes(held)


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_python_reads_what_a_native_program_keeps(tmp_path: Path, level: str) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", tmp_path / "blocks", HERE / "blocks.elisa"],
                   check=True, timeout=120)
    folder = tmp_path / "folder"
    folder.mkdir()
    assert subprocess.run([tmp_path / "blocks", folder], timeout=20).returncode == 0
    library = BlockLibrary(folder / "deep/blocks", save, Path.read_bytes)
    assert {name: library.get(name) for name in library.names()} == {"c": b"third", "a": b"newer", "e": b"fifth"}
    assert library.readers("c") == ("two",)
    parts = PartStore(folder / "parts", save, Path.read_bytes)
    assert [parts.get(name) for name in "xy"] == [b"later", b"beside"]


def test_a_block_or_part_is_brought_to_the_drive_once(tmp_path: Path) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", tmp_path / "blocks", HERE / "blocks.elisa"],
                   check=True, timeout=120)
    folder = tmp_path.resolve() / "folder"
    folder.mkdir()
    told = watched([tmp_path / "blocks", folder], tmp_path)
    placed = [at for at, call in enumerate(told) if call[0] == "named" and call[2].endswith((".block", ".part"))]
    assert placed
    for at in placed:
        # The contents before the name, and the folder after it.
        assert told[at - 1][:2] == ["kept", told[at][1]] and told[at + 1] == ["kept", str(Path(told[at][2]).parent), "0"]
    # What was written under another name before that did not go to the drive as well.
    beside = {told[at][1] for at in placed}
    earlier = {call[1] for call in told if call[0] == "named" and call[2] in beside}
    assert earlier and not any(call[0] == "kept" and call[1] in earlier for call in told)


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_a_native_program_joins_experts_to_blocks(tmp_path: Path, level: str) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", tmp_path / "joining", HERE / "joining.elisa"],
                   check=True, timeout=120)
    folder = tmp_path / "folder"
    folder.mkdir()
    assert subprocess.run([tmp_path / "joining", folder], timeout=20).returncode == 0
    library = BlockLibrary(folder / "joined", save, Path.read_bytes)
    assert library.reading("new") == ("b", "c", "new") and library.get("new") == b"n4"
    assert KeyIndex(folder / "keys", 2).nearest(np.array([10.2, 0.0]), 3) == ("10", "11", "09")
