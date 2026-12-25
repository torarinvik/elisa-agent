"""Run the native test programs of relations between the values of their own observations, and of structures and graphs of parts,
without Python in the process."""

import os
import subprocess
from pathlib import Path

import pytest

from nca import native


@pytest.mark.parametrize("level", ("-O0", "-O2"))
@pytest.mark.parametrize("source", ("relations", "structured"))
def test_program(tmp_path: Path, source: str, level: str) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    program = tmp_path / source
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", program, Path(__file__).with_name(f"{source}.elisa")],
                   check=True, timeout=120)
    assert subprocess.run([program], timeout=20).returncode == 0
