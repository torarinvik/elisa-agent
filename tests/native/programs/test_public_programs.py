"""Elisa programs without Python that use a public file each and exit with the first check that fails."""

import os
import subprocess
from pathlib import Path

import pytest

from nca import native

HERE = Path(__file__).parent


@pytest.mark.parametrize("level", ("-O0", "-O2"))
@pytest.mark.parametrize("source", ("carried_judgements", "shared_parts"))
def test_program(tmp_path: Path, source: str, level: str) -> None:
    if not (compiler := os.getenv("ELISA_STAGE1")):
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    program = tmp_path / source
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "exe", "-o", program, HERE / f"{source}.elisa"], check=True,
                   timeout=120)
    assert subprocess.run([program], timeout=20).returncode == 0
