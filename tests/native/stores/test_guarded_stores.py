"""Run the native test programs in which experts try every call of the stores under several policies."""

import os
import subprocess
from pathlib import Path

import pytest

from nca import native


@pytest.mark.parametrize("optimization", ("-O0", "-O2"))
@pytest.mark.parametrize("name", ("guarded", "guarded_folders"))
def test_an_expert_reads_and_writes_only_what_the_run_grants_it(name: str, optimization: str, tmp_path: Path) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    program = tmp_path / name
    subprocess.run([compiler, *native.compile_flags(), optimization, "-emit", "exe", "-o", program,
                    Path(__file__).with_name(f"{name}.elisa")], check=True, timeout=120)
    assert subprocess.run([program, tmp_path / "store"], timeout=60).returncode == 0
