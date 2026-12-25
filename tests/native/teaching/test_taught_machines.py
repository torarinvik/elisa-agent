"""Elisa programs teach machines by takeover, keep them, learn on from bytes, mend the parts of a machine (§52), and learn them from answers
to sequences (§51). They also pass skills along a chain (§81) and regulate when keys may change (§86)."""
from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from nca import native

HERE = Path(__file__).parent


@pytest.mark.parametrize("level", ("-O0", "-O2"))
@pytest.mark.parametrize("source", ("taught", "amended", "questioned", "passed", "regulated"))
def test_machines_are_taught_and_kept_without_python(tmp_path: Path, source: str, level: str) -> None:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to run the native integration tests")
    program = tmp_path / source
    subprocess.run([compiler, *native.compile_flags(), level, "-emit", "obj", "-o", program.with_suffix(".o"), HERE / f"{source}.elisa"],
                   check=True, timeout=120, env=native.object_environment())
    subprocess.run(["cc", program.with_suffix(".o"), runtime, "-lm", "-o", program], check=True, timeout=30)
    assert subprocess.run([program], timeout=60).returncode == 0
