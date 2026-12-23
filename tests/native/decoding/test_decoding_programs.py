"""Decoding from Elisa programs, with no Python in the process."""

import os
import subprocess
from pathlib import Path

import pytest

from nca import native


def built(name: str, output: Path) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", output,
                    Path(__file__).with_name(f"{name}.elisa")], check=True, timeout=180)
    return output


@pytest.mark.parametrize("name", ["sequences", "evaluation", "climbs", "selective_answers"])
def test_a_program_reads_evaluates_and_answers_selectively(name: str, tmp_path: Path) -> None:
    assert subprocess.run([built(name, tmp_path / name)], check=False, timeout=30).returncode == 0


def test_a_program_keeps_a_choice_among_priors(tmp_path: Path) -> None:
    program = built("prior_choice", tmp_path / "prior_choice")
    assert subprocess.run([program, tmp_path / "selection"], check=False, timeout=30).returncode == 0
    assert (tmp_path / "selection").stat().st_size > 0
