"""Run the native test program of record stores, alone and in several processes at once."""

import os
import random
import struct
import subprocess
from pathlib import Path

import pytest

from nca import native
from nca.effects import expert_scope
from nca.memory import IndexedStore, MemoryRecord


@pytest.fixture(scope="module")
def program(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = os.getenv("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to build the native test program")
    built = tmp_path_factory.mktemp("records") / "records"
    subprocess.run([compiler, *native.compile_flags(), "-O2", "-emit", "exe", "-o", built,
                    Path(__file__).with_name("records.elisa")], check=True, timeout=120)
    return built


def test_records_of_an_elisa_program(program: Path, tmp_path: Path) -> None:
    store = tmp_path / "store"
    for exit_code in (0, 80):  # A second run finds the store there and makes no other.
        assert subprocess.run([program, store], timeout=60).returncode == exit_code


def test_writers_at_once_lose_nothing(program: Path, tmp_path: Path) -> None:
    store = tmp_path / "store"
    assert subprocess.run([program, store], timeout=60).returncode == 0
    letters = "abcdefgh"
    writers = [subprocess.Popen([program, store, "add", letter]) for letter in letters]
    assert [writer.wait(timeout=60) for writer in writers] == [0] * len(letters)
    assert subprocess.run([program, store, "has", letters], timeout=60).returncode == 0


def _numbers(chance: random.Random) -> list[float]:
    """Numbers of each kind that a record may have, some at the edge of what 64 bits or a double hold."""
    real, = struct.unpack("d", chance.randbytes(8))
    return [chance.choice([0, 1, True, False, -1, 2**53 + 1, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 10**308]),
            chance.randrange(-10**18, 10**18), chance.randrange(10**18, 10**40), chance.choice([0.0, -0.0, 1.0, 1e16, 1e-5, 5e-324]),
            real if real - real == 0 else 0.5]


def _records(chance: random.Random, count: int) -> list[MemoryRecord]:
    made: list[MemoryRecord] = []
    for place in range(count):
        parents = tuple(chance.sample(made, min(len(made), chance.randrange(4))))
        kind = chance.choice(["item", "seq[?a]"])
        same = [parent.ref for parent in parents if parent.type_id == kind]
        made.append(MemoryRecord(
            kind, bytes([place % 256]) * chance.randrange(9), "".join(chance.choices('aø🎵"\\\n\x01', k=chance.randrange(1, 6))),
            chance.choice(_numbers(chance)), tuple(parent.ref for parent in parents),
            chance.choice([None, 0, 1, True, False, 0.0, -0.0, 1.0, chance.random(), 5e-324]),
            chance.choice([None, *same])))
    return made


def test_a_record_read_and_written_again_keeps_its_reference(program: Path, tmp_path: Path) -> None:
    store = IndexedStore(tmp_path / "store")
    store.create_channels(1, 1, capacity_bytes=1 << 24)
    both = frozenset({"read", "write"})
    given = _records(random.Random(7), 400)
    with expert_scope(both):
        store.records(read_effect="read", write_effect="write").append_many(given)
        assert subprocess.run([program, tmp_path / "store", "copy", "records"], timeout=60).returncode == 0
        copy = store.records(read_effect="read", write_effect="write", channel="copy")
        found = [record for _, _, record in copy.replay(limit=1000)]
        # Equal numbers of another kind make another record, which `repr` tells apart and `==` does not.
        assert list(map(repr, found)) == list(dict.fromkeys(map(repr, given)))
        assert [record.ref for record in found] == list(dict.fromkeys(record.ref for record in given))


def test_python_reads_the_numbers_of_an_elisa_program(program: Path, tmp_path: Path) -> None:
    assert subprocess.run([program, tmp_path / "store"], timeout=60).returncode == 0
    channel = IndexedStore(tmp_path / "store").records(read_effect="read", write_effect="write", channel="numbers")
    with expert_scope(frozenset({"read"})):
        rows = channel.replay(limit=20)
    for _, reference, record in rows:
        assert record.ref == reference and record.confidence is True
        assert record.payload.decode() == (str(record.observed_at).lower() if record.observed_at is True or record.observed_at is False
                                           else repr(record.observed_at))
    assert [record.observed_at for _, _, record in rows] == [
        True, False, 1, -2**63, 2**53 + 1, 2**63, 1.0, -0.0, 5e-324]
