"""Atomic batches of durable working-memory writes through Elisa."""

from __future__ import annotations

import sqlite3
from array import array
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import TypedDict

from nca import native
from nca.memory.records import MemoryFull


@dataclass(frozen=True)
class PageFrame:
    """One clock step of page writes (channel, address, bytes, optional key) and expiry."""

    clock: int
    rows: Sequence[tuple[str, int, bytes, bytes | None]] = ()
    expire: Mapping[str, int] = field(default_factory=dict)


class _Page(TypedDict):
    address: int
    encoded: bytes
    keyed: bool
    key: bytes


class _Channel(TypedDict):
    name: str
    expires: bool
    cutoff: int
    pages: list[_Page]


class _Frame(TypedDict):
    clock: int
    channels: list[_Channel]


def _frame(frame: PageFrame) -> _Frame:
    groups: dict[str, list[_Page]] = {name: [] for name in frame.expire}
    for name, address, encoded, key in frame.rows:
        groups.setdefault(name, []).append(
            dict(address=address, encoded=encoded, keyed=key is not None, key=key or b"")
        )
    return dict(clock=frame.clock, channels=[
        dict(name=name, expires=name in frame.expire, cutoff=frame.expire.get(name, 0), pages=pages)
        for name, pages in groups.items()
    ])


class PageJournal:
    """Write pages in an existing host-provisioned version 4 store.

    A batch opens one writer transaction. Each frame expires old unpinned
    pages before admitting its writes. If any frame fails, the entire batch
    rolls back, including the clock, expiry and byte charges. Calls require
    the native extension. Keep the provisioned file at this path.

    CPython holds its interpreter lock during the native call. Serialize
    writers within the interpreter. Independent processes use SQLite's lock.
    """

    def __init__(self, path: str | Path) -> None:
        self._path = Path(path).absolute().as_uri()
        kernel = native.load("page_journal")
        if kernel is None:
            raise ImportError("page journaling requires the native Elisa extension")
        self._kernel = kernel

    def write(self, frames: Sequence[PageFrame]) -> int:
        """Commit the frames and return the committed clock."""
        try:
            clock: int = self._kernel.write(self._path, [_frame(frame) for frame in frames])
        except self._kernel.PageJournalError as error:
            self._raise(error.code, error.payload)
            raise
        return clock

    def write_encoded(self, names: Sequence[str], frames: array[int] | memoryview,
                      groups: array[int] | memoryview, pages: array[int] | memoryview,
                      payload: bytes | memoryview) -> int:
        """Commit packed signed 64-bit rows and their contiguous byte payload.

        Frame rows are (clock, group end). Group rows are (name index, expiry
        flag, cutoff, page end). Page rows are (address, encoded end, key end).
        Ends are exclusive row or byte offsets. A key end of -1 means no key.
        """
        try:
            clock: int = self._kernel.write_encoded(self._path, names, frames, groups, pages, payload)
        except self._kernel.PageJournalError as error:
            self._raise(error.code, error.payload)
            raise
        return clock

    @staticmethod
    def _raise(code: int, sqlite_code: int) -> None:
        # Match the order of PageJournalError in the Elisa definition.
        if code == 1:
            if sqlite_code & 255 == sqlite3.SQLITE_CONSTRAINT:
                raise sqlite3.IntegrityError(f"page journal constraint violation ({sqlite_code})")
            raise sqlite3.OperationalError(f"page journal SQLite error ({sqlite_code})")
        if code == 2:
            raise ValueError("page journal requires a version 4 store with valid accounting")
        if code == 3:
            raise ValueError("invalid page journal frame")
        if code == 4:
            raise ValueError("cannot rewind the store clock")
        if code == 5:
            raise MemoryFull("the store's logical-byte capacity is exhausted")
        if code == 6:
            raise ValueError("channel already bound to another kind of data")
