"""Atomic durable working-memory writes and snapshot reads through Elisa."""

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


class PageReadResult(TypedDict):
    """Clock of the read snapshot and the written row and byte counts."""

    clock: int
    rows: int
    bytes: int


class CachedPageReadResult(PageReadResult):
    """Snapshot receipt with resident hits and backing store lookups."""

    hits: int
    fetches: int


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
    """Read and write pages in an existing host-provisioned version 4 store.

    A batch opens one writer transaction. Each frame expires old unpinned
    pages before admitting its writes. If any frame fails, the entire batch
    rolls back, including the clock, expiry and byte charges. Calls require
    the native extension. Keep the provisioned file at this path.

    The binding releases the GIL while SQLite serializes writers. Keep
    borrowed buffers unchanged until a call returns.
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

    def advance_encoded(self, start: int, names: Sequence[str], limits: array[int] | memoryview,
                        sizes: array[int] | memoryview, payload: bytes | memoryview) -> int:
        """Commit consecutive working-memory steps if the durable clock equals start.

        Each step supplies one (value length, key length) pair per channel.
        Use -1 for absence. Retention limits count steps, with zero for unlimited.
        """
        try:
            clock: int = self._kernel.advance_encoded(self._path, start, names, limits, sizes, payload)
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

    def read_into(self, names: Sequence[str], ranges: array[int] | memoryview,
                  rows: array[int] | memoryview, payload: bytearray | memoryview) -> PageReadResult:
        """Read inclusive ranges using one snapshot of the committed store.

        The packed signed 64-bit input triples are (channel index, first address,
        last address). The output triples are (range index, address, exclusive
        payload end), in range order and then ascending address. Equal byte ends
        represent empty pages. Use disjoint output buffers. The prefixes written
        have lengths `3 * result["rows"]` and `result["bytes"]`.
        Insufficient capacity raises `BufferError` and preserves both buffers.
        """
        try:
            result: PageReadResult = self._kernel.read_into(self._path, names, ranges, rows, payload)
        except self._kernel.PageJournalError as error:
            self._raise(error.code, error.payload)
            raise
        return result

    def read_cached_into(self, names: Sequence[str], points: array[int] | memoryview,
                         rows: array[int] | memoryview, payload: bytearray | memoryview, *,
                         resident_bytes: int, resident_entries: int) -> CachedPageReadResult:
        """Read point addresses in one snapshot with an initially empty LRU.

        Input pairs are (channel index, address) and channel names must be unique.
        Outputs follow the format and capacity rules of `read_into`.
        Both limits are nonnegative. Pages
        larger than the byte budget are returned and evict the cache. Empty
        pages consume an entry. Missing addresses contribute a lookup and
        produce no row. Residency lasts for this call.
        """
        try:
            result: CachedPageReadResult = self._kernel.read_cached_into(
                self._path, names, points, rows, payload,
                {"bytes": resident_bytes, "entries": resident_entries},
            )
        except self._kernel.PageJournalError as error:
            self._raise(error.code, error.payload)
            raise
        return result

    def _read_working_into(self, clock: int, names: Sequence[str], capacities: Mapping[str, int | None],
                           pending: Mapping[tuple[str, int], tuple[bytes, bytes | None]],
                           points: array[int] | memoryview, rows: array[int] | memoryview,
                           payload: bytearray | memoryview, resident_bytes: int,
                           resident_entries: int) -> CachedPageReadResult:
        channels = []
        for name in names:
            page = pending.get((name, clock))
            channels.append(dict(retention=capacities[name] or 0, pending=page is not None,
                                 encoded=page[0] if page is not None else b""))
        try:
            result: CachedPageReadResult = self._kernel.read_working_into(
                self._path, {"clock": clock, "channels": channels}, names, points, rows, payload,
                {"bytes": resident_bytes, "entries": resident_entries},
            )
        except self._kernel.PageJournalError as error:
            self._raise(error.code, error.payload)
            raise
        return result

    @staticmethod
    def _raise(code: int, sqlite_code: int | None) -> None:
        # Match the order of PageJournalError in the Elisa definition.
        if code == 1:
            if sqlite_code is None:
                raise RuntimeError("the native journal did not report a SQLite error code")
            if sqlite_code & 255 == sqlite3.SQLITE_CONSTRAINT:
                raise sqlite3.IntegrityError(f"page journal constraint violation ({sqlite_code})")
            raise sqlite3.OperationalError(f"page journal SQLite error ({sqlite_code})")
        if code == 2:
            raise ValueError("page journal requires a version 4 store with valid accounting")
        if code == 3:
            raise ValueError("invalid page journal input")
        if code == 4:
            raise ValueError("cannot rewind the store clock")
        if code == 5:
            raise MemoryFull("the store's logical-byte capacity is exhausted")
        if code == 6:
            raise ValueError("channel already bound to another kind of data")
        if code == 9:
            raise ValueError("store clock changed before the batch could start")
        if code == 8:
            raise BufferError("page journal read outputs are too small")
