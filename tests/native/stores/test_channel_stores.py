"""Run the native test program of channel stores, and kill it while it writes."""

import os
import subprocess
import time
from pathlib import Path

import pytest

from nca import native


@pytest.fixture(scope="module")
def program(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path_factory.mktemp("stores") / "channels"
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", built,
                    Path(__file__).with_name("channels.elisa")], check=True, timeout=120)
    return built


def test_channel_stores(program: Path, tmp_path: Path) -> None:
    assert subprocess.run([program, tmp_path / "store"], timeout=20).returncode == 0


def test_a_store_of_the_earlier_format_is_named(program: Path) -> None:
    old = Path(__file__).parents[2] / "memory/old_stores/fourth.sqlite"
    before = old.read_bytes()
    assert subprocess.run([program, old, "earlier"], timeout=20).returncode == 0
    assert old.read_bytes() == before


def test_killed_writer_leaves_whole_steps(program: Path, tmp_path: Path) -> None:
    for attempt in range(12):
        store = tmp_path / f"store{attempt}"
        writer = subprocess.Popen([program, store, "write"])
        try:
            # Past the first steps, at another moment each time.
            deadline = time.monotonic() + 30
            while not store.exists() or store.stat().st_size < 20000:
                assert writer.poll() is None and time.monotonic() < deadline, "the writer took no steps"
                time.sleep(0.002)
            time.sleep(0.0137 * attempt)
            assert writer.poll() is None, "the writer ended by itself"
        finally:
            writer.kill()
            writer.wait()
        assert subprocess.run([program, store, "check"], timeout=60).returncode == 0
