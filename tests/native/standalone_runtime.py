"""Link Stage0 hosts that include their own collection runtime."""

import os
import subprocess
import sys
from pathlib import Path

import pytest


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
