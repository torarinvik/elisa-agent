"""The calls of a program that decide what stands of its files after a power cut."""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest


def watched(arguments: list[str | Path], folder: Path) -> list[list[str]]:
    """Runs a program, and gives what ``watching/watched_files.c`` tells of it. The library is built in ``folder``."""
    if not shutil.which("cc"):
        pytest.skip("the library that watches the calls needs a C compiler")
    library, calls, apple = folder / "watched", folder / "calls", sys.platform == "darwin"
    subprocess.run(["cc", "-dynamiclib" if apple else "-shared", "-fPIC", "-o", library, Path(__file__).with_name("watching") / "watched_files.c",
                    "-ldl"], check=True, timeout=60)
    subprocess.run(arguments, check=True, timeout=30, env={
        **os.environ, "DYLD_INSERT_LIBRARIES" if apple else "LD_PRELOAD": str(library), "WATCHED_FILES": str(calls)})
    return [line.split("\t") for line in calls.read_text().splitlines()]
