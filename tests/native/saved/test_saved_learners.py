"""Learners and results that Elisa programs keep in files, with no Python in the process."""

import importlib.util
import os
import subprocess
import sys
import sysconfig
from pathlib import Path

import pytest

from nca import native


def built(name: str, output: Path, kind: str) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", kind, "-o", output,
                    Path(__file__).with_name(f"{name}.elisa")], check=True, timeout=180,
                   env=dict(os.environ, PYTHON_BIN=sys.executable))
    return output


@pytest.mark.parametrize("name", ["credit", "gaze", "parts", "results", "retained", "runner", "signs"])
def test_a_program_saves_what_it_has_and_goes_on_with_it(name: str, tmp_path: Path) -> None:
    program = built(name, tmp_path / name, "exe")
    assert subprocess.run([program, tmp_path / "learner"], check=False, timeout=30).returncode == 0
    assert (tmp_path / "learner").stat().st_size > 0


def test_what_a_struct_is_given_stays_in_the_memory_that_it_owns(tmp_path: Path) -> None:
    module = built("owned_fields", tmp_path / f"owned_fields{sysconfig.get_config_var('EXT_SUFFIX')}", "pymodule-so")
    spec = importlib.util.spec_from_file_location("owned_fields", module)
    assert spec is not None and spec.loader is not None
    fields = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fields)
    held = [fields.filled(1000 * first) for first in range(6)]
    assert [fields.total(holder) for holder in held] == [sum(range(1000 * first, 1000 * first + 1000)) for first in range(6)]
