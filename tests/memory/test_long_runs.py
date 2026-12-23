"""A memory that lives long takes no more room than what it holds."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

from nca import native

# Each run is a process of its own, since a process never forgets the most memory it took.
RUN = """
import random, resource, sys
from array import array
from nca.memory import Codec, Store, WorkingMemory

PAGE = 4096
path, name = sys.argv[1:]
memory = WorkingMemory({"x": 16, "kept": 4}, store=Store(path, capacity_bytes=10**8), resident_bytes=0,
                       codecs={"x": Codec(bytes, bytes)})
other = Store(path, capacity_bytes=10**8)
sizes, payload = array("q", [PAGE, 4] * 8), (bytes(PAGE) + b"name") * 8


def steps() -> None:
    memory.advance_encoded(sizes, payload)


def step() -> None:
    memory.write("x", bytes(PAGE), b"key")
    memory.write("kept", object(), b"key")
    memory.scratch.note(f"note {memory.step % 7}", 1, life=3)
    memory.advance()


def reads() -> None:
    memory.at("x", memory.step - 5)
    memory.recent("x", 8)
    memory.newest("x", b"name")
    rows = array("q", [0]) * 48
    points = array("q", [0, memory.step - 3] * 16)
    memory.read_encoded_into(points, rows, bytearray(16 * PAGE), resident_entries=4)


def pins() -> None:
    memory.pin("x", memory.step - 5)
    memory.release("x", memory.step - 5)


def elsewhere() -> None:
    other.write([], memory.step)
    memory.store.read("x", memory.step - 9, memory.step)


def peak() -> int:
    most = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return most if sys.platform == "darwin" else 1024 * most


for _ in range(3):
    steps()
for _ in range(100):
    globals()[name]()
before = peak()
for _ in range(600):
    globals()[name]()
print(peak() - before)
"""


@pytest.mark.skipif(native.load("working_memory") is None, reason="needs the native working memory")
@pytest.mark.parametrize("name", ["steps", "step", "reads", "pins", "elsewhere"])
def test_calls_leave_nothing_behind(tmp_path: Path, name: str) -> None:
    done = subprocess.run([sys.executable, "-c", RUN, str(tmp_path / "store"), name], capture_output=True, text=True,
                          timeout=120)
    assert done.returncode == 0, done.stderr
    # One page or one directory left behind by each call would come to three times this.
    assert int(done.stdout) < 800_000
