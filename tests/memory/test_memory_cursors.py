"""Append-cursor state-machine links to NCA.Execution.Memory (§43.12)."""

import sqlite3
from collections.abc import Callable
from itertools import product
from pathlib import Path

import pytest

from nca.memory import MemoryBackend
from nca.memory.sqlite import MemoryStore
from test_memory import READ, WRITE, authority, record, store


def sqlite_store(path: Path) -> MemoryStore:
    return MemoryStore(path, capacity_bytes=10000, read_effect=READ, write_effect=WRITE)


@pytest.mark.parametrize("provision", [store, sqlite_store])
def test_cursor_survives_deleting_newest_and_reopening_empty_store(
        tmp_path: Path, provision: Callable[[Path], MemoryBackend]) -> None:
    path = tmp_path / "memory.sqlite"
    memory = provision(path)
    with authority():
        first = memory.append(record(b"first"))
        cursor = memory.scan(limit=1)[0][0]
        memory.remove(first)
    memory.close()
    memory = provision(path)
    with authority():
        second = memory.append(record(b"second"))
        assert memory.scan(after=cursor, limit=1) == ((cursor + 1, second),)
    memory.close()


@pytest.mark.parametrize("provision", [store, sqlite_store])
def test_all_small_append_eviction_reopen_traces(
        tmp_path: Path, provision: Callable[[Path], MemoryBackend]) -> None:
    """Exhaust four-operation traces against cursorAppend/cursorErase.
    A duplicate is an identity transition; reopening preserves metadata."""
    for trial, actions in enumerate(product(range(4), repeat=4)):
        path = tmp_path / f"{trial}.sqlite"
        memory = provision(path)
        high = 0
        live: dict[int, str] = {}
        with authority():
            for action in actions:
                if action == 0 or (action == 3 and not live):
                    high += 1
                    live[high] = memory.append(record(str(high).encode()))
                elif action == 1 and live:
                    position = max(live)
                    memory.remove(live.pop(position))
                elif action == 2:
                    memory.close()
                    memory = provision(path)
                elif action == 3:
                    reference = live[max(live)]
                    assert memory.append(memory.get(reference)) == reference
                assert memory.scan(limit=10) == tuple(live.items())
        memory.close()


def legacy_database(path: Path, version: int) -> str:
    """A record store as it was written before channels, holding one record at position 7 of 9 issued."""
    kept = record(b"kept")
    with sqlite3.connect(path) as db:
        db.execute("CREATE TABLE memory_meta (id INTEGER PRIMARY KEY, version INTEGER, capacity INTEGER, "
                   "used INTEGER, records INTEGER" + (", position INTEGER NOT NULL DEFAULT 0)" if version == 2 else ")"))
        db.execute("INSERT INTO memory_meta VALUES (1, ?, 10000, ?, 1" + (", 9)" if version == 2 else ")"),
                   (version, len(kept.encode()) + len(kept.ref)))
        db.execute("CREATE TABLE memory_records (ref TEXT PRIMARY KEY, encoded BLOB NOT NULL, "
                   "position INTEGER UNIQUE NOT NULL) WITHOUT ROWID")
        db.execute("CREATE TABLE memory_parents (parent TEXT NOT NULL, child TEXT NOT NULL, "
                   "PRIMARY KEY (parent, child)) WITHOUT ROWID")
        db.execute("INSERT INTO memory_records VALUES (?, ?, 7)", (kept.ref, kept.encode()))
    return kept.ref


def test_a_store_from_before_channels_is_taken_over_with_its_positions(tmp_path: Path) -> None:
    path = tmp_path / "old.sqlite"
    kept = legacy_database(path, 2)
    for opening in range(2):
        memory = sqlite_store(path)
        with authority():
            assert memory.get(kept) == record(b"kept")
            assert memory.usage() == (len(record(b"kept").encode()) + len(kept), 1)
            assert memory.scan(limit=5)[0] == (7, kept)
            child = memory.append(record(b"child", parents=(kept,)))
            assert memory.scan(after=9, limit=1) == ((10 + opening, child),)
            with pytest.raises(ValueError, match="parent"):
                memory.remove(kept)
            memory.remove(child)
        memory.close()


def test_legacy_deleted_positions_cannot_be_silently_reconstructed(tmp_path: Path) -> None:
    path = tmp_path / "older.sqlite"
    legacy_database(path, 1)
    with pytest.raises(ValueError, match="schema 1"):
        sqlite_store(path)


def test_record_and_cursor_counter_rollback_together(tmp_path: Path) -> None:
    path = tmp_path / "memory.sqlite"
    memory = sqlite_store(path)
    with sqlite3.connect(path) as db:
        db.execute("CREATE TRIGGER deny_counter BEFORE INSERT ON channels "
                   "BEGIN SELECT RAISE(ABORT, 'injected failure'); END")
    with authority():
        with pytest.raises(sqlite3.IntegrityError, match="injected failure"):
            memory.append(record())
        assert memory.usage() == (0, 0)
        assert memory.scan(limit=1) == ()
    with sqlite3.connect(path) as db:
        db.execute("DROP TRIGGER deny_counter")
    with authority():
        reference = memory.append(record())
        assert memory.scan(limit=1) == ((1, reference),)
    memory.close()


def test_old_cursor_migration_needs_a_valid_bound_and_known_version(tmp_path: Path) -> None:
    from nca.memory.store import Store

    path = tmp_path / "old.sqlite"
    legacy_database(path, 1)
    with pytest.raises(ValueError, match="cursor"):
        Store(path, capacity_bytes=10000, legacy_cursor=6)
    db = Store(path, capacity_bytes=10000, legacy_cursor=17)
    records = db.records(read_effect="test.recall", write_effect="test.append")
    with authority():
        assert records.append_position(record(b"new"))[0] == 18
    db.close()
    future = tmp_path / "future.sqlite"
    legacy_database(future, 2)
    with sqlite3.connect(future) as connection:
        connection.execute("UPDATE memory_meta SET version=999")
    with pytest.raises(ValueError, match="version"):
        sqlite_store(future)
    with sqlite3.connect(future) as connection:
        assert connection.execute("SELECT version FROM memory_meta").fetchone() == (999,)


def test_previous_channel_layout_reopens_with_distinct_kinds(tmp_path: Path) -> None:
    path = tmp_path / "channels.sqlite"
    memory = sqlite_store(path)
    with authority():
        reference = memory.append(record())
    memory.store.write([("page", 1, b"a", None)], 1)
    memory.close()
    with sqlite3.connect(path) as connection:
        connection.execute("ALTER TABLE channels DROP COLUMN kind")
        connection.execute("UPDATE store_meta SET version=3")
    again = MemoryStore(path, capacity_bytes=10000, read_effect="test.recall", write_effect="test.append")
    assert again.store.read("page", 1) == [(1, b"a")]
    with authority():
        assert again.get(reference) == record()
    with pytest.raises(ValueError, match="channel"):
        again.store.write([("records", 2, b"b", None)], 2)
    again.close()
