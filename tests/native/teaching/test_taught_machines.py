"""An Elisa program teaches machines by takeover, keeps them and learns on from bytes (§52)."""
from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from nca import native

HERE = Path(__file__).parent


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_machines_are_taught_and_kept_without_python(tmp_path: Path, level: str) -> None:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to run the native integration tests")
    program = tmp_path / "taught"
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "obj", "-o", program.with_suffix(".o"), HERE / "taught.elisa"],
                   check=True, timeout=120, env=native.object_environment())
    subprocess.run(["cc", program.with_suffix(".o"), runtime, "-lm", "-o", program], check=True, timeout=30)
    assert subprocess.run([program], timeout=60).returncode == 0
