"""Elisa programs without Python that use a public file each and exit with the first check that fails."""

import os
import subprocess
import sys
from pathlib import Path

import pytest

from nca import native

HERE = Path(__file__).parent


def compiled(source: Path, kind: str, target: Path, *flags: str) -> Path:
    if not (compiler := os.getenv("ELISA_STAGE1")):
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    subprocess.run([compiler, *native.compile_flags(), *flags, "-emit", kind, "-o", target, source], check=True, timeout=120,
                   env=native.object_environment() if kind == "obj" else None)
    return target


def built(source: str, level: str, directory: Path) -> Path:
    return compiled(HERE / f"{source}.elisa", "exe", directory / source, level)


def shared(source: str, directory: Path) -> Path:
    """One of the libraries that the tests ask as experts."""
    target = directory / f"{source}.so"
    subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    compiled(HERE.parent / f"{source}.elisa", "obj", directory / f"{source}.o"), "-o", target], check=True, timeout=30)
    return target


@pytest.mark.parametrize("level", ("-O0", "-O2"))
@pytest.mark.parametrize("source", ("carried_judgements", "shared_parts"))
def test_program(tmp_path: Path, source: str, level: str) -> None:
    assert subprocess.run([built(source, level, tmp_path)], timeout=20).returncode == 0


@pytest.mark.parametrize("level", ("-O0", "-O2"))
def test_a_kept_learner(tmp_path: Path, level: str) -> None:
    program = built("kept_learner", level, tmp_path)
    libraries = [shared(source, tmp_path) for source in ("expert", "hesitant", "learner")]
    assert subprocess.run([program, *libraries], timeout=20).returncode == 0
