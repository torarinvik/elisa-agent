"""The core's C library, built and tested once without Python for every test that calls it."""

import fcntl
import os
import shutil
import subprocess
from pathlib import Path

import pytest

INTERFACE = Path(__file__).parents[2] / "src/nca/native/interface"


@pytest.fixture(scope="session")
def agent_library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The folder of the built library, its C tests passed, with the test experts in ``experts``.

    Test processes that run side by side share the folder that ``ELISA_AGENT_LIBRARY`` names: the first builds in
    it, and the others wait for that."""
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler or not os.getenv("ELISA_LEARN_SOURCES") or not shutil.which("make") or not shutil.which("cc"):
        pytest.skip("needs ELISA_STAGE1, ELISA_LEARN_SOURCES, make and a C compiler")
    shared = os.getenv("ELISA_AGENT_LIBRARY")
    folder = Path(shared).resolve() if shared else tmp_path_factory.mktemp("library")
    folder.mkdir(parents=True, exist_ok=True)
    # Two compilers at once, unless the caller says otherwise.
    environment = os.environ | {"MAKEFLAGS": os.getenv("MAKEFLAGS", "-j2")}
    tested = folder / "tested"
    with (folder / "lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        # The judge comes after the C tests, one of which opens every library in its folder.
        for target in ("library" if tested.exists() else "test", folder / "experts/judge.so"):
            built = subprocess.run(["make", "-C", INTERFACE, target, f"ELISAC={compiler}", f"BUILD={folder}"], env=environment,
                                   capture_output=True, text=True, timeout=600, check=False)
            assert built.returncode == 0, built.stderr
        tested.touch()
    return folder
