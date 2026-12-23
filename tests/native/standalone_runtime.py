"""Link Stage0 hosts that include their own collection runtime."""

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from nca import native

# Stage0's objects hold fixed addresses on Linux, so a program of them is linked as Stage0 links its own.
STAGE0_PROGRAM = () if sys.platform == "darwin" else ("-no-pie",)


def embedded_runtime(directory: Path, level: str) -> Path:
    if level == "-O2":
        root = os.getenv("ELISA_STAGE0_SOURCE_ROOT")
        if not root:
            pytest.skip("set ELISA_STAGE0_SOURCE_ROOT to the Stage0 compiler source directory")
        return Path(root) / "runtime" / "profile_hooks.c"
    # Debug objects retain formatting and string helpers. Link their runtime
    # separately because the executable already defines its own arena.
    runtime = os.getenv("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ for the Stage0 debug runtime")
    library = directory / "libelisacore.so"
    shared = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run(["cc", shared, runtime, "-lm", "-o", library], check=True, timeout=10)
    return library


def planner_project(directory: Path, entry: Path) -> tuple[str, ...]:
    """Stage0 accepts include directories through its project interface."""
    learn = Path(os.environ[native.LEARN_SOURCES]).resolve()
    target = {"entry": str(entry.resolve()), "include-dirs": [str(learn)]}
    project = directory / "project.json"
    project.write_text(json.dumps({"targets": {"planner": target}}))
    return "build", "--project", str(project)
