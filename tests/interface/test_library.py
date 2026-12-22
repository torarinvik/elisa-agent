"""Build the core's C library without Python and read the store its C caller wrote."""

import os
import shutil
import subprocess
from pathlib import Path

import pytest

from nca.memory.indexed import IndexedStore

INTERFACE = Path(__file__).parents[2] / "src/nca/native/interface"


def test_c_caller_and_python_share_a_store(tmp_path: Path) -> None:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler or not os.getenv("ELISA_LEARN_SOURCES") or not os.getenv("ELISA_RUNTIME_OBJ") or not shutil.which("make") or not shutil.which("cc"):
        pytest.skip("needs ELISA_STAGE1, ELISA_LEARN_SOURCES, ELISA_RUNTIME_OBJ, make and a C compiler")
    built = subprocess.run(["make", "-j3", "-C", INTERFACE, "test", f"ELISAC={compiler}", f"BUILD={tmp_path}"],
                           capture_output=True, text=True, timeout=240, check=False)
    assert built.returncode == 0, built.stderr
    store = IndexedStore(tmp_path / "store")
    receipt = store.inspect()
    assert (receipt["store"], receipt["clock"]) == (7, 40)
    rows = store.read_channel("seen")["rows"]
    assert [(row["address"], row["bytes"]) for row in rows] == [
        (step, f"entry {step}".encode()) for step in range(25, 41)]
