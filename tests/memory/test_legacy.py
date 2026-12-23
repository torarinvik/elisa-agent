"""Cross-format fixtures for offline SQLite migration."""

import shutil
import sqlite3
import struct
from array import array
from pathlib import Path

import pytest

from nca import native
from nca.effects import effect_scope, expert_scope
from nca.memory import ChannelBatch, ChannelWrite, IndexedStore, MemoryRecord, StoreConflict
from nca.memory.store import Store
from nca.memory.indexed import PageChange, PageReceipt
from nca.memory.legacy import import_sqlite, import_sqlite_runner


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


def test_resume_after_commit(source: Path, tmp_path: Path) -> None:
    workspace = tmp_path / "private"
    target = tmp_path / "output"
    whole = IndexedStore(tmp_path / "whole")
    done = import_sqlite(source, tmp_path / "whole", workspace=tmp_path / "first")

    def copied(channel: int, address: int) -> PageChange:
        ends, data = array("q", [0]), bytearray(200)
        whole.read_into([dict(channel=channel, address=address)], ends, data)
        return dict(channel=channel, address=address, bytes=bytes(data[:ends[0]]))

    # An attempt that ended after its first four pages.
    workspace.mkdir(mode=0o700)
    stage = IndexedStore(workspace / "snapshot")
    started = stage.create(done["store"], 1, [copied(0, 0)], clock=done["clock"])
    stage.update(started, 2, [copied(0, 1), copied(1, 2), copied(1, 4), copied(2, 2)])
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


def test_native_channel_queries(source: Path, tmp_path: Path) -> None:
    name = "μ\x00"
    original = Store(source, capacity_bytes=10000)
    try:
        original.write([(name, i, bytes([i]) * i, b"k" if i % 2 else None)
                        for i in range(70)], 70)
        original.pin(name, 5, True)
        target = tmp_path / "native"
        receipt = import_sqlite(source, target, workspace=tmp_path / "private")
        store = IndexedStore(target)
        for channel in (name, "a", "b", "unknown"):
            for first, last in ((0, 90), (4, 7), (7, 7), (5, 1), (90, 100)):
                result = store.read_channel(channel, first, last)
                assert result["receipt"] == receipt
                assert (result["used"], result["capacity"]) == original.usage()
                assert result["rows"] == [
                    dict(address=address, bytes=data, pinned=original.pinned(channel, address))
                    for address, data in original.read(channel, first, last)
                ]
            for key in (b"k", b"", b"missing"):
                expected = original.newest(channel, key)
                rows = store.read_channel(channel, key=key, payload=False, payload_bytes=0)["rows"]
                assert rows == ([] if expected is None else [
                    dict(address=expected, pinned=original.pinned(channel, expected), bytes=b"")
                ])
        assert store.read_channel(name, 1, 6, key=b"k", payload_bytes=5)["rows"] == [
            dict(address=5, bytes=b"\x05" * 5, pinned=True)
        ]
        with pytest.raises(BufferError):
            store.read_channel(name, 1, 3, payload_bytes=5)
    finally:
        original.close()


def test_native_channel_rejects_missing_metadata(source: Path, tmp_path: Path) -> None:
    output = tmp_path / "native"
    receipt = import_sqlite(source, output, workspace=tmp_path / "private")
    store = IndexedStore(output)
    store.update(receipt, 900, [dict(channel=2, address=4, expire_before=True, bytes=b"\0")])
    with pytest.raises(ValueError, match="damaged"):
        store.read_channel("a")


def test_channel_payload_integrity_boundary(source: Path, tmp_path: Path) -> None:
    output = tmp_path / "native"
    import_sqlite(source, output, workspace=tmp_path / "private")
    data = output.read_bytes()
    assert data.count(b"value") == 1
    output.write_bytes(data.replace(b"value", b"fault"))
    store = IndexedStore(output)
    assert store.read_channel("a", 4, 4, payload=False, payload_bytes=0)["rows"] == [
        dict(address=4, pinned=False, bytes=b"")
    ]
    with pytest.raises(ValueError, match="damaged"):
        store.read_channel("a", 4, 4)


def test_extend_imported_channels(source: Path, tmp_path: Path) -> None:
    output = tmp_path / "native"
    receipt = import_sqlite(source, output, workspace=tmp_path / "private")
    store = IndexedStore(output)
    with pytest.raises(StoreConflict):
        store.write_channel(receipt, 91, 7, "b", [dict(address=9, bytes=b"x", key=b"")])
    original = Store(source, capacity_bytes=10000)
    try:
        for step, name in enumerate(("a", "μ", "a", "μ"), 7):
            rows: list[ChannelWrite] = [
                dict(address=i, bytes=bytes([step]) * (i % 9), keyed=True, key=b"k" if i % 2 else b"")
                for i in range(25 * step, 25 * step + 25)
            ]
            original.write([(name, row["address"], row["bytes"], row["key"]) for row in rows], step)
            receipt = store.write_channel(receipt, 100 + step, step, name, rows)
            result = IndexedStore(output).read_channel(name)
            assert result["receipt"] == receipt and receipt["clock"] == original.clock()
            assert (result["used"], result["capacity"]) == original.usage()
            assert result["rows"] == [
                dict(address=i, bytes=data, pinned=original.pinned(name, i))
                for i, data in original.read(name, 0, 1000)
            ]
            assert store.read_channel(name, key=b"k")["rows"][0]["address"] == original.newest(name, b"k")
    finally:
        original.close()


def test_native_retention_matches_sqlite(source: Path, tmp_path: Path) -> None:
    target = tmp_path / "native"
    receipt = import_sqlite(source, target, workspace=tmp_path / "private")
    original = Store(source, capacity_bytes=10000)
    try:
        store = IndexedStore(target)
        changes: list[ChannelWrite] = [
            dict(address=i, bytes=bytes([i % 256]) * (i % 9), keyed=True, key=b"k\0")
            for i in range(5, 250)
        ]
        original.write([("a", row["address"], row["bytes"], row["key"]) for row in changes], 250)
        receipt = store.write_channel(receipt, 100, 250, "a", changes)
        for transaction, (address, pin, before) in enumerate([
            (101, True, 0), (0, True, 0), (183, True, 183), (225, True, 250),
            (2, False, 250), (183, False, 250), (225, False, 250), (101, False, 250),
        ], 101):
            original.pin("a", address, pin, before=before)
            receipt = store.pin_channel(receipt, transaction, "a", address, pin, before=before)
            store = IndexedStore(target)
            result = store.read_channel("a")
            assert result["receipt"] == receipt
            assert receipt["clock"] == original.clock()
            assert (result["used"], result["capacity"]) == original.usage()
            assert result["rows"] == [
                dict(address=i, bytes=value, pinned=original.pinned("a", i))
                for i, value in original.read("a", 0, 250)
            ]
            newest = original.newest("a", b"k\0")
            assert [row["address"] for row in store.read_channel("a", key=b"k\0")["rows"]] == (
                [] if newest is None else [newest]
            )
        assert page_cursor(store, 1) == 249
        assert page_cursor(store, 2) == 3
    finally:
        original.close()


def page_cursor(store: IndexedStore, channel: int) -> int:
    data = bytearray(100)
    store.read_into([dict(channel=0, address=channel)], array("q", [-1]), data)
    return int.from_bytes(data[1:9], "little")


def test_multi_channel_frames_match_reopened_sqlite(source: Path, tmp_path: Path) -> None:
    path = tmp_path / "frames"
    receipt = import_sqlite(source, path, workspace=tmp_path / "private")
    names = ("a", "μ", "z", "late")
    for clock in range(7, 33):
        original = Store(source, capacity_bytes=10000)
        try:
            batches: list[ChannelBatch] = []
            rows: list[tuple[str, int, bytes, bytes | None]] = []
            cutoffs = {name: clock - 12 + index for index, name in enumerate(names)}
            for name in names if clock % 2 else reversed(names):
                value = name.encode() * clock
                key = bytes([clock % 3])
                rows.append((name, clock, value, key))
                batches.append(dict(name=name.encode(), before=cutoffs[name], writes=[
                    dict(address=clock, bytes=value, key=key, keyed=True)
                ]))
            original.write(rows, clock, expire=cutoffs)
            before = receipt
            receipt = IndexedStore(path).write_frame(before, 100 + clock, clock, batches)
            assert receipt["generation"] == before["generation"] + 1
            assert receipt["clock"] == original.clock()
            for name in names:
                result = IndexedStore(path).read_channel(name)
                assert result["receipt"] == receipt
                assert (result["used"], result["capacity"]) == original.usage()
                assert [(row["address"], row["bytes"]) for row in result["rows"]] == original.read(name, 0, clock)
        finally:
            original.close()
    with pytest.raises(StoreConflict):
        IndexedStore(path).write_frame(receipt, 999, 33, [
            dict(name=b"a", writes=[], before=33),
            dict(name=b"b", writes=[dict(address=4, bytes=b"bad", key=b"")]),
        ])
    assert IndexedStore(path).inspect() == receipt


def test_imported_records_keep_high_water_mark(source: Path, tmp_path: Path) -> None:
    target = tmp_path / "records"
    receipt = import_sqlite(source, target, workspace=tmp_path / "private")
    store = IndexedStore(target)
    records = store.records(channel="b", read_effect="read", write_effect="write")
    assert store.inspect() == receipt
    with expert_scope(frozenset({"read", "write"})):
        first, second = records.scan(limit=5)
        assert records.get(second[1]).supersedes == first[1]
        with pytest.raises(ValueError, match="parent"):
            records.remove(first[1])
        assert records.append_position(MemoryRecord("item", b"next", "source", 4.0))[0] == 4
        assert store.read_channel("a")["rows"][0]["pinned"]


def test_supersession_matches_sqlite_across_reopen(source: Path, tmp_path: Path) -> None:
    target = tmp_path / "records"
    import_sqlite(source, target, workspace=tmp_path / "private")
    for step in range(6):
        legacy = Store(source, capacity_bytes=10000)
        try:
            indexed = IndexedStore(target)
            with expert_scope(frozenset({"read", "write"})):
                left = legacy.records(channel="b", read_effect="read", write_effect="write")
                right = indexed.records(channel="b", read_effect="read", write_effect="write")
                first, *_, last = left.scan(limit=20)
                parents = (first[1], last[1], last[1])
                replacement = MemoryRecord("item", bytes([step]), 'quoted "source" λ', step + 0.5,
                                           parents, confidence=0.25, supersedes=last[1])
                wrong = MemoryRecord("seq[item]", b"", "source", step, parents, supersedes=last[1])
                for backend in (left, right):
                    with pytest.raises(ValueError, match="different type"):
                        backend.append(wrong)
                    with pytest.raises(ValueError, match="parent"):
                        backend.remove(first[1])
                assert left.append_position(replacement) == right.append_position(replacement)
                assert left.append_position(replacement) == right.append_position(replacement)
                assert left.scan(limit=20) == right.scan(limit=20)
                assert left.get(replacement.ref) == right.get(replacement.ref) == replacement
                assert left.usage() == right.usage()
                assert legacy.usage()[0] == indexed.read_channel("a")["used"]
        finally:
            legacy.close()

@pytest.mark.parametrize("invalid", ["key", "pin", "unexpected", "missing-checkpoint"])
def test_runner_rejects_lossy_layout_before_staging(tmp_path: Path, invalid: str) -> None:
    source = tmp_path / "runner.db"
    store = Store(source, capacity_bytes=10000)
    try:
        store.write([("configuration", 0, b"config", b"" if invalid == "key" else None)],
                    int(invalid == "missing-checkpoint"))
        if invalid == "pin":
            store.pin("configuration", 0, True)
        if invalid == "unexpected":
            store.write([("extra", 0, b"protected", None)], 0)
    finally:
        store.close()
    before = source.read_bytes()
    target = tmp_path / "output"
    workspace = tmp_path / "work"
    with pytest.raises(ValueError, match="pins or keys|dedicated runner|checkpoint"):
        import_sqlite_runner(source, target, workspace=workspace, upgrade=Path(__file__))
    assert not target.exists() and not workspace.exists()
    assert source.read_bytes() == before


@pytest.mark.parametrize("live", [False, True])
def test_runner_channels_keep_their_numbers(tmp_path: Path, live: bool) -> None:
    """Also while the old store still has a write-ahead log."""
    if native.load("old_stores") is None:
        pytest.skip("requires the kernel for old stores")
    tool = shutil.which("true")
    assert tool is not None
    source, target = tmp_path / "runner.db", tmp_path / "output"
    checkpoint = b"NCAS\x02\0\0\0" + bytes(20)
    store = Store(source, capacity_bytes=10000)
    store.write([("configuration", 0, b"config", None), ("batches", 3, b"batch", None), ("results", 1, b"", None)], 0)
    store.write([("learned", 2, checkpoint, None)], 2)
    if not live:
        store.close()

    def imported() -> PageReceipt:
        return import_sqlite_runner(source, target, workspace=tmp_path / "work", upgrade=Path(tool), batch_pages=2)

    receipt = imported()
    assert (receipt["entries"], receipt["clock"]) == (4, 2) and imported() == receipt
    ends, data = array("q", [0]) * 5, bytearray(100)
    IndexedStore(target).read_into([dict(channel=channel, address=address) for channel, address in
                                    ((1, 0), (2, 3), (3, 1), (4, 2), (4, 0))], ends, data)
    assert ends.tolist() == [6, 11, 11, 11 + len(checkpoint), -1]
    assert data[:ends[3]] == b"configbatch" + checkpoint
    if live:
        store.close()
