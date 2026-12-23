"""Elisa programs that keep what they believe as bytes and go on from them, without Python."""
from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest


@pytest.mark.parametrize("level", ["-O0", "-O2"])
@pytest.mark.parametrize("name", ["causal_structures", "competing_explanations", "sealed_forecasts"])
def test_a_program_goes_on_from_the_beliefs_it_kept(tmp_path: Path, name: str, level: str) -> None:
    compiler, learn = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_LEARN_SOURCES")
    if not compiler or not learn:
        pytest.skip("set ELISA_STAGE1 and ELISA_LEARN_SOURCES to build the program")
    source, program = Path(__file__).with_name(name + ".elisa"), tmp_path / name
    subprocess.run([compiler, level, "-Wnever-leak=strict", "-I", learn, "-emit", "exe", "-o", program, source],
                   check=True, timeout=120)
    assert subprocess.run([program], check=False, timeout=30).returncode == 0
