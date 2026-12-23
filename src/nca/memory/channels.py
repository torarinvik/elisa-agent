"""Receipt-bound access to named native pages for interactive working memory."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Iterable, Mapping, Sequence
from itertools import accumulate, count
from pathlib import Path
from secrets import randbits
from threading import Lock
from typing import TYPE_CHECKING, TypeVar
from weakref import WeakSet

from nca import native
from nca.memory.indexed import ChannelRow, IndexedStore, PageReceipt, StoreConflict

if TYPE_CHECKING:
    from nca.memory.indexed_records import IndexedRecords
    from nca.memory.working import WorkingMemory

Result = TypeVar("Result")


#: The most bytes one read gives and one write stages.
ROOM = 64 << 20


def transaction_id(receipt: PageReceipt) -> int:
    transaction = randbits(64)
    while not transaction or transaction == receipt["transaction"]:
        transaction = randbits(64)
    return transaction


def _packed_names(names: Iterable[str]) -> tuple[bytes, array[int]]:
    encoded = [name.encode() for name in names]
    return b"".join(encoded), array("q", accumulate(map(len, encoded)))


def _pages(rows: Iterable[ChannelRow]) -> list[tuple[int, bytes]]:
    return [(row["address"], row["bytes"]) for row in rows]


class IndexedChannels:
    """One user's handle on a store file: the native session that holds its newest snapshot between calls.

    A write is on disk when it returns. This handle keeps to the snapshots it made itself: once another writer has
    published, each call raises ``StoreConflict``.
    """

    _exact = True

    def __init__(self, store: IndexedStore) -> None:
        self.store = store
        kernel = native.load("store_sessions")
        if kernel is None:
            raise ImportError("named channels require the native store_sessions extension")
        self._kernel = kernel
        self._lock = Lock()
        self._session = kernel.opened(store._path, self._exact, store._budget)
        self._call(kernel.refresh)

    def _call(self, function: Callable[..., Result], *arguments: object) -> Result:
        """One native call. It lets other threads run while it waits for the disk, so the handle is locked."""
        self._check_open()
        try:
            with self._lock:
                return function(self._session, *arguments)
        except self._kernel.RootError as error:
            self.store._raise(error.variant)
            raise

    def _check_open(self) -> None:
        return None

    @property
    def receipt(self) -> PageReceipt:
        """The snapshot this handle holds."""
        receipt: PageReceipt = self._kernel.receipt(self._session)
        return receipt

    def clock(self) -> int:
        return self.receipt["clock"]

    def write(self, rows: Iterable[tuple[str, int, bytes, bytes | None]], clock: int, *,
              expire: Mapping[str, int] | None = None, expected_clock: int | None = None) -> None:
        """Add pages of (channel, address, value, key), let go of each channel's unpinned pages before the address
        that ``expire`` gives, and set the clock, all or nothing."""
        places = dict(zip(expire or (), count()))
        cutoffs = array("q", (expire or {}).values())
        cells, payload, end = array("q"), [], 0
        for channel, address, data, key in rows:
            if channel not in places:
                places[channel] = len(places)
                cutoffs.append(0)
            end += len(data)
            cells.extend((places[channel], address, end, -1 if key is None else end + len(key)))
            payload.append(data)
            if key is not None:
                payload.append(key)
                end += len(key)
        self._call(self._kernel.write, self.receipt["clock"] if expected_clock is None else expected_clock, clock,
                   *_packed_names(places), cutoffs, cells, b"".join(payload))

    def advance_encoded(self, names: Sequence[str], limits: array[int], sizes: array[int] | memoryview,
                        payload: bytes | memoryview, *, expected_clock: int | None = None) -> int:
        """Write one step for each row of (value length, key length) pairs, and return the clock after them."""
        self._call(self._kernel.advance, self.receipt["clock"] if expected_clock is None else expected_clock,
                   *_packed_names(names), limits, sizes, payload, ROOM)
        return self.receipt["clock"]

    def read(self, channel: str, first: int, last: int | None = None) -> list[tuple[int, bytes]]:
        final = first if last is None else last
        if final < 0:
            return []
        return _pages(self._call(self._kernel.read_range, channel.encode(), max(0, first), final, ROOM))

    def read_some(self, channel: str, addresses: Sequence[int]) -> list[tuple[int, bytes]]:
        """The pages there are at some addresses, in the order of the addresses, each read at most once."""
        try:
            wanted = array("q", addresses)
        except (OverflowError, TypeError):
            raise ValueError("page addresses must be signed 64-bit integers") from None
        points = array("Q", sorted({address for address in wanted if address >= 0}))
        return _pages(self._call(self._kernel.read_selection, channel.encode(), points, ROOM)) if points else []

    def newest(self, channel: str, key: bytes) -> int | None:
        return self._call(self._kernel.newest, channel.encode(), key)

    def pinned(self, channel: str, address: int) -> bool:
        return address >= 0 and bool(self._call(self._kernel.pinned, channel.encode(), address))

    def pin(self, channel: str, address: int, pinned: bool, *, before: int | None = None) -> None:
        if address >= 0:
            self._call(self._kernel.pin, self.receipt["clock"], channel.encode(), address, pinned, before or 0)


def provision(path: str | Path, capacity_bytes: int, legacy_cursor: int | None) -> IndexedStore:
    """Open or exclusively create a named file with the requested capacity."""
    if legacy_cursor is not None:
        raise ValueError("legacy_cursor requires explicit SQLite migration")
    if type(capacity_bytes) is not int or not 0 <= capacity_bytes < 1 << 63:
        raise ValueError("capacity_bytes must be a nonnegative signed 64-bit size")
    if not path or str(path) == ":memory:":
        raise ValueError("a durable store requires a file-backed path")
    target = Path(path)
    store = IndexedStore(target)
    if not target.exists():
        try:
            store.create_channels(randbits(63) or 1, 1, capacity_bytes=capacity_bytes)
        except OSError:
            # Another creator can win exclusive publication. Validate its
            # catalog just as for any other pre-existing store.
            if not target.exists():
                raise
    try:
        catalog = store.read_channel("records", last=0, payload=False)
    except ValueError as error:
        with target.open("rb") as stream:
            if stream.read(16) == b"SQLite format 3\x00":
                raise ValueError("migrate the SQLite store explicitly with nca.memory.legacy.import_sqlite") from error
        raise
    if catalog["capacity"] != capacity_bytes:
        raise ValueError("store capacity does not match capacity_bytes")
    return store


class Store(IndexedChannels):
    """Interactive native channels sharing a durable clock and logical byte limit.

    Other handles may write records to the same file, and this one goes on from whatever was published last.
    """

    _exact = False

    def __init__(self, path: str | Path, *, capacity_bytes: int, adopt: str = "records",
                 legacy_cursor: int | None = None) -> None:
        if adopt != "records":
            raise ValueError("adopt requires explicit SQLite migration")
        self._closed = False
        self._records: WeakSet[IndexedRecords] = WeakSet()
        self._memories: WeakSet[WorkingMemory] = WeakSet()
        super().__init__(provision(path, capacity_bytes, legacy_cursor))

    def close(self) -> None:
        self._closed = True
        for records in self._records:
            records.close()
        for memory in self._memories:
            memory._close_store()

    def _check_open(self) -> None:
        if self._closed:
            raise RuntimeError("store is closed")

    def clock(self) -> int:
        self._call(self._kernel.refresh)
        return super().clock()

    def usage(self) -> tuple[int, int]:
        self._call(self._kernel.refresh)
        return self._kernel.used(self._session), self._kernel.capacity(self._session)

    def records(self, *, read_effect: str, write_effect: str, channel: str = "records") -> IndexedRecords:
        self._check_open()
        try:
            records = self.store.records(read_effect=read_effect, write_effect=write_effect, channel=channel)
            self._records.add(records)
            return records
        except StoreConflict as error:
            raise ValueError("channel cannot be claimed for records") from error

    def write(self, rows: Iterable[tuple[str, int, bytes, bytes | None]], clock: int, *,
              expire: Mapping[str, int] | None = None, expected_clock: int | None = None) -> None:
        current = self.clock()
        if expected_clock is not None and current != expected_clock:
            raise StoreConflict("working memory clock changed")
        if clock < current:
            raise ValueError("cannot rewind the store clock")
        super().write(rows, clock, expire=expire, expected_clock=current)

    def check_clock(self, expected_clock: int) -> None:
        self._check_open()
        if self.receipt["clock"] != expected_clock:
            raise StoreConflict("working memory clock changed")

    def advance_encoded(self, names: Sequence[str], limits: array[int], sizes: array[int] | memoryview,
                        payload: bytes | memoryview, *, expected_clock: int | None = None) -> int:
        current = self.clock() if expected_clock is None else expected_clock
        return super().advance_encoded(names, limits, sizes, payload, expected_clock=current)

    def pin(self, channel: str, address: int, pinned: bool, *, before: int | None = None) -> None:
        if address >= 0 and self._call(self._kernel.pinned, channel.encode(), address) is not None:
            super().pin(channel, address, pinned, before=before)
        elif before is not None:
            self.forget(channel, before)

    def forget(self, channel: str, before: int) -> None:
        if before > 0:
            self._call(self._kernel.forget, self.clock(), channel.encode(), before)
