"""Run the live loop's native test program against expert libraries built for it."""

import os
import subprocess
from pathlib import Path

import pytest

from nca import native


def test_live_loop(tmp_path: Path) -> None:
    compiler, runtime = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ for standalone integration")
    here = Path(__file__).parent
    folder = tmp_path / "experts"
    folder.mkdir()
    native.build_expert(Path(compiler), here / "summing.elisa", Path(runtime), folder / "summing.so")
    # An expert whose output no channel carries joins nothing and is left out.
    native.build_expert(Path(compiler), here.parents[1] / "interface/described.elisa", Path(runtime),
                        folder / "first.so")
    fitted = tmp_path / "fitted"
    fitted.mkdir()
    native.build_expert(Path(compiler), here / "fitted.elisa", Path(runtime), fitted / "fitted.so")
    program = tmp_path / "loop"
    subprocess.run([compiler, *native.compile_flags(), "-l", "dl", "-emit", "exe", "-o", program,
                    here / "loop.elisa"], check=True, timeout=120)
    finished = subprocess.run([program, "experts", tmp_path / "channels", fitted, here / "loop_format_1.bin"], cwd=tmp_path, timeout=20)
    assert finished.returncode == 0
