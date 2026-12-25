"""An Elisa program may include any one public file, whatever else it includes."""

import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pytest

from nca import native

SOURCES = sorted(native.PUBLIC.rglob("*.elisa"))
FOLDERS = sorted({source.parent for source in SOURCES})


def refusal(compiler: str, source: Path, output: Path) -> str:
    """What the compiler says of a program that includes this one file, or nothing where it compiles. Functions that ask the
    program by an effect have no code before it answers, so a file with no others needs the program's own."""
    program = output.with_suffix(".elisa")
    program.write_text(f'include "{source}"\n\ndef main() -> i32:\n    0\n')
    done = subprocess.run([compiler, *native.compile_flags(), "-O0", "-emit", "obj", "-o", output, program], check=False,
                          timeout=120, env=native.object_environment(), capture_output=True, text=True)
    return "" if done.returncode == 0 else f"{source.relative_to(native.PUBLIC)}: {done.stderr[-2000:]}"


@pytest.mark.parametrize("folder", FOLDERS, ids=[folder.relative_to(native.PUBLIC).as_posix() for folder in FOLDERS])
def test_every_public_file_brings_all_that_it_needs(tmp_path: Path, folder: Path) -> None:
    """Four files are compiled at a time."""
    if not (compiler := os.getenv("ELISA_STAGE1")):
        pytest.skip("set ELISA_STAGE1 to compile the public files")
    sources = [source for source in SOURCES if source.parent == folder]
    with ThreadPoolExecutor(4) as compilers:
        refusals = list(compilers.map(lambda place: refusal(compiler, sources[place], tmp_path / f"{place}.o"), range(len(sources))))
    assert not [text for text in refusals if text]
