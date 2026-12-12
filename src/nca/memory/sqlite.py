"""Single-channel SQLite API for callers that provision only episodic records."""
from __future__ import annotations

from pathlib import Path

from nca.memory.store import Records, Store


class MemoryStore(Records):
    """Provision the default record channel and own its store until close."""

    def __init__(self, path: str | Path, *, capacity_bytes: int, read_effect: str,
                 write_effect: str, legacy_cursor: int | None = None) -> None:
        store = Store(path, capacity_bytes=capacity_bytes, legacy_cursor=legacy_cursor)
        try:
            super().__init__(store, "records", read_effect, write_effect)
        except Exception:
            store.close()
            raise


def record_store(path: str | Path, *, capacity_bytes: int, read_effect: str, write_effect: str,
                 legacy_cursor: int | None = None) -> Records:
    """A store opened for its channel of records alone."""
    return MemoryStore(path, capacity_bytes=capacity_bytes, read_effect=read_effect, write_effect=write_effect,
                       legacy_cursor=legacy_cursor)
