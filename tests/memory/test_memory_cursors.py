"""Append-cursor state-machine links to NCA.Execution.Memory (§43.12)."""

from collections.abc import Callable
from itertools import product
from pathlib import Path

import pytest

from nca.memory import MemoryBackend
from sqlite_store import SqliteRecords, sqlite_records
from test_memory import READ, WRITE, authority, record, store


def earlier(path: Path) -> SqliteRecords:
    """The earlier store, whose positions the present one has to give out alike."""
    return sqlite_records(path, capacity_bytes=10000, read_effect=READ, write_effect=WRITE)


@pytest.mark.parametrize("provision", [store, earlier])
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


@pytest.mark.parametrize("provision", [store, earlier])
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
