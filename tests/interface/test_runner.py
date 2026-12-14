"""Exercise the standalone runner across process boundaries with versioned records."""

import os
import struct
import subprocess
from pathlib import Path

import pytest

from nca import native
from nca.memory.store import Store


def text(value: bytes) -> bytes:
    return struct.pack("<I", len(value)) + value


def integers(*values: int) -> bytes:
    return struct.pack(f"<I{len(values)}q", len(values), *values)


def numbers(*values: float) -> bytes:
    return struct.pack(f"<I{len(values)}d", len(values), *values)


def header(tag: bytes) -> bytes:
    return tag + struct.pack("<I", 1)


def test_restart_and_failed_batch(tmp_path: Path) -> None:
    compiler, runtime = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ for standalone integration")
    here = Path(__file__).parent
    folder = tmp_path / "libraries"
    folder.mkdir()
    describer = tmp_path / "describer.so"
    native.build_expert(Path(compiler), here / "described.elisa", Path(runtime), folder / "first.so")
    native.build_expert(Path(compiler), here.parent / "native/describer.elisa", Path(runtime), describer)
    runner = tmp_path / "runner"
    subprocess.run([compiler, *native.compile_flags(), "-l", "sqlite3", "-l", "dl", "-emit", "exe",
                    "-o", runner, native.ABI.parent / "runner/runner.elisa"], check=True, timeout=25)
    configuration = b"".join((
        header(b"NCAR"), text(os.fsencode(folder)), text(os.fsencode(describer)),
        struct.pack("<qd", 1, 1.), integers(), struct.pack("<dI", 1., 1),
        text(b"example.first"), text(b"1.0"), struct.pack("<qq", 0, -1), numbers(), numbers(1.),
        struct.pack("<I", 0), text(b"example.value"), text(b"example.byte"),
        integers(2, -1, 1, -1, -1), struct.pack("<d", 0.),
    ))
    path = tmp_path / "store.db"
    store = Store(path, capacity_bytes=65536)
    try:
        rows = [("configuration", 0, configuration, None)]
        for index, payload in enumerate((b"A", b"B")):
            batch = header(b"NCAB") + text(payload) + integers(1) + numbers(float(index))
            rows.append(("batches", index, batch, None))
        store.write(rows, 0)
        for done, expected in enumerate((b"A", b"B"), 1):
            subprocess.run([runner, path, "1"], check=True, timeout=5)
            assert store.clock() == done
            result = header(b"NCAO") + struct.pack("<qqq", 2, 1, 1) + integers(0) + integers(1) + text(expected)
            assert store.read("results", done - 1, done - 1) == [(done - 1, result)]
            state = store.read("learned", 0, done)
            assert len(state) == 1 and state[0][0] == done
            assert state[0][1].startswith(header(b"NCAS") + struct.pack("<q", done)
                                           + integers(done) + numbers(float(done - 1)))
        subprocess.run([runner, path], check=True, timeout=5)
        store.write([("batches", 2, b"truncated", None)], 2)
        assert subprocess.run([runner, path], timeout=5).returncode == 3
        assert store.clock() == 2
        assert store.read("learned", 0, 3) == state
        assert not store.read("results", 2, 2)
    finally:
        store.close()
