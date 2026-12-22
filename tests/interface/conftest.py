"""The core's C library, built and tested once without Python for every test that calls it."""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

INTERFACE = Path(__file__).parents[2] / "src/nca/native/interface"


@pytest.fixture(scope="session")
def agent_library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The folder of the built library, its C tests passed, with the test experts in ``experts``."""
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler or not os.getenv("ELISA_LEARN_SOURCES") or not shutil.which("make") or not shutil.which("cc"):
        pytest.skip("needs ELISA_STAGE1, ELISA_LEARN_SOURCES, make and a C compiler")
    folder = tmp_path_factory.mktemp("library")
    built = subprocess.run(["make", "-C", INTERFACE, "test", folder / "experts/judge.so", f"ELISAC={compiler}", f"BUILD={folder}"],
                           capture_output=True, text=True, timeout=280, check=False)
    assert built.returncode == 0, built.stderr
    return folder
