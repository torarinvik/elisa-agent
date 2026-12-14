"""Cross-format fixtures for offline SQLite migration."""

import sqlite3
import struct
from array import array
from pathlib import Path
from typing import Never

import pytest

from nca import native
from nca.effects import effect_scope, expert_scope
from nca.memory import IndexedStore, MemoryRecord, Store, StoreConflict
from nca.memory.indexed import PageChange, PageReceipt
from nca.memory.legacy import import_sqlite


@pytest.fixture
def source(tmp_path: Path) -> Path:
    if native.load("indexed_pages") is None:
        pytest.skip("requires native indexed pages")
    path = tmp_path / "source?#"
    original = Store(path, capacity_bytes=10000)
    original.write([("a", 2, b"", b""), ("a", 4, b"value", None)], 6)
    original.pin("a", 2, True)
    records = original.records(channel="b", read_effect="read", write_effect="write")
    with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
        first = records.append(MemoryRecord("item", b"old", "source", 1.0))
        records.append(MemoryRecord("item", b"new", "source", 2.0, (first,), supersedes=first))
        records.remove(records.append(MemoryRecord("item", b"gone", "source", 3.0)))
    original.close()
    return path


def test_import_v4(source: Path, tmp_path: Path) -> None:
    before = source.read_bytes()
    output = tmp_path / "native"
    workspace = tmp_path / "private"
    result = import_sqlite(source, output, workspace=workspace, batch_pages=3)
    assert result["entries"] == 11 and result["clock"] == 6
    assert result == import_sqlite(source, output, workspace=workspace, batch_pages=1)
    assert source.read_bytes() == before
    store = IndexedStore(output)

    def page(channel: int, address: int) -> bytes:
        data = bytearray(10000)
        ends = array("q", [-1])
        assert store.read_into([dict(channel=channel, address=address)], ends, data) == result
        assert ends[0] >= 0
        return bytes(data[:ends[0]])

    assert page(0, 1) == struct.pack("<BQQQ", 1, 4, 5, 2) + b"a"
    assert page(1, 2) == b"" and page(2, 2) == b"\x03"
    assert page(1, 4) == b"value" and page(2, 4) == b"\x00"
    assert struct.unpack("<BQQQ", page(0, 2)[:-1])[1] == 3
    first = MemoryRecord("item", b"old", "source", 1.0)
    second = MemoryRecord("item", b"new", "source", 2.0, (first.ref,), supersedes=first.ref)
    for index, record in enumerate((first, second), 1):
        assert page(3, index) == record.encode()
        assert page(4, index) == b"\x00" + record.ref.encode()


def test_resume_after_commit(source: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    workspace = tmp_path / "private"
    target = tmp_path / "output"
    update = IndexedStore.update

    def interrupt(self: IndexedStore, previous: PageReceipt, transaction: int,
                  changes: list[PageChange]) -> Never:
        update(self, previous, transaction, changes)
        raise InterruptedError

    with monkeypatch.context() as patch:
        patch.setattr(IndexedStore, "update", interrupt)
        with pytest.raises(InterruptedError):
            import_sqlite(source, target, workspace=workspace, batch_pages=4)
    assert not target.exists()
    stage = IndexedStore(workspace / "snapshot")
    partial = stage.inspect()
    assert partial["entries"] == 5
    with sqlite3.connect(source) as db:
        db.execute("UPDATE entries SET pinned=0 WHERE channel='a'")
    with pytest.raises(StoreConflict):
        import_sqlite(source, target, workspace=workspace)
    assert not target.exists() and stage.inspect() == partial
    with db:
        db.execute("UPDATE entries SET pinned=1 WHERE channel='a' AND address=2")
    db.close()
    result = import_sqlite(source, target, workspace=workspace, batch_pages=2)
    assert result["store"] == partial["store"]
    assert result["generation"] == partial["generation"] + 3


@pytest.mark.parametrize("damage", [
    "CREATE TABLE unknown_state (value BLOB)",
    "DELETE FROM parents",
    "UPDATE channels SET used=0",
    "UPDATE entries SET ref='broken' WHERE address=1",
    "UPDATE store_meta SET version=5",
])
def test_reject_damaged_source(source: Path, tmp_path: Path, damage: str) -> None:
    with sqlite3.connect(source) as db:
        db.execute(damage)
    db.close()
    target = tmp_path / "native"
    with pytest.raises(ValueError):
        import_sqlite(source, target, workspace=tmp_path / "private")
    assert not target.exists()


def test_existing_destination_and_budget(source: Path, tmp_path: Path) -> None:
    workspace = tmp_path / "private"
    target = tmp_path / "native"
    with pytest.raises(BufferError):
        import_sqlite(source, target, workspace=workspace, directory_bytes=455)
    assert not workspace.exists() and not target.exists()
    IndexedStore(target).create(1, 1, [], clock=6)
    before = target.read_bytes()
    with pytest.raises(StoreConflict):
        import_sqlite(source, target, workspace=workspace)
    assert target.read_bytes() == before


def test_reserved_paths(source: Path, tmp_path: Path) -> None:
    workspace = tmp_path / "private"
    for target in (source, Path(str(source) + "-wal"), workspace / "snapshot"):
        with pytest.raises(ValueError, match="separate"):
            import_sqlite(source, target, workspace=workspace)
    assert not workspace.exists()


def test_empty_snapshot(tmp_path: Path) -> None:
    empty = tmp_path / "empty"
    Store(empty, capacity_bytes=0).close()
    receipt = import_sqlite(empty, tmp_path / "target", workspace=tmp_path / "private")
    assert receipt["entries"] == 1 and receipt["clock"] == 0
