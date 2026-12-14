"""Receipt-bound access to named native pages for interactive working memory."""

from __future__ import annotations

from array import array
from collections.abc import Mapping, Sequence
from pathlib import Path
from secrets import randbits
from typing import TYPE_CHECKING
from weakref import WeakSet

from nca.memory.indexed import ChannelBatch, ChannelRow, ChannelWrite, IndexedStore, PageReceipt, StoreConflict


if TYPE_CHECKING:
    from nca.memory.indexed_records import IndexedRecords


def transaction_id(receipt: PageReceipt) -> int:
    transaction = randbits(64)
    while not transaction or transaction == receipt["transaction"]:
        transaction = randbits(64)
    return transaction


class IndexedChannels:
    """Keep one writer's receipt separate from other users of the same file."""

    def __init__(self, store: IndexedStore) -> None:
        self.store = store
        self.receipt = store.inspect()

    def clock(self) -> int:
        return self.receipt["clock"]

    def write(self, rows: Sequence[tuple[str, int, bytes, bytes | None]], clock: int, *,
              expire: Mapping[str, int]) -> None:
        writes: dict[str, list[ChannelWrite]] = {name: [] for name in expire}
        for channel, address, data, key in rows:
            writes.setdefault(channel, []).append(dict(address=address, bytes=data, keyed=key is not None, key=key or b""))
        batches: list[ChannelBatch] = [
            dict(name=name.encode(), writes=pages, before=expire.get(name, 0)) for name, pages in writes.items()]
        self.receipt = self.store.write_frame(self.receipt, transaction_id(self.receipt), clock, batches)

    def advance_encoded(self, names: Sequence[str], limits: array[int], sizes: array[int] | memoryview,
                        payload: bytes | memoryview) -> int:
        self.receipt = self.store.advance_encoded(self.receipt, transaction_id(self.receipt), names, limits, sizes, payload)
        return self.receipt["clock"]

    def _rows(self, channel: str, first: int = 0, last: int = (1 << 63) - 1, *,
              key: bytes | None = None, payload: bool = True) -> list[ChannelRow]:
        if last < 0:
            return []
        result = self.store.read_channel(channel, max(0, first), last, key=key, payload=payload)
        if result["receipt"] != self.receipt:
            raise StoreConflict("working memory snapshot changed")
        return result["rows"]

    def read(self, channel: str, first: int, last: int | None = None) -> list[tuple[int, bytes]]:
        return [(row["address"], row["bytes"]) for row in self._rows(channel, first, first if last is None else last)]

    def read_some(self, channel: str, addresses: Sequence[int]) -> list[tuple[int, bytes]]:
        return [row for address in sorted(set(addresses)) for row in self.read(channel, address)]

    def newest(self, channel: str, key: bytes) -> int | None:
        rows = self._rows(channel, key=key, payload=False)
        return rows[0]["address"] if rows else None

    def pinned(self, channel: str, address: int) -> bool:
        rows = self._rows(channel, address, address, payload=False)
        return bool(rows and rows[0]["pinned"])

    def pin(self, channel: str, address: int, pinned: bool, *, before: int | None = None) -> None:
        if address < 0:
            return
        self.receipt = self.store.pin_channel(self.receipt, transaction_id(self.receipt), channel, address, pinned,
                                              before=before or 0)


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
    """Interactive native channels sharing a durable clock and logical byte limit."""

    def __init__(self, path: str | Path, *, capacity_bytes: int, adopt: str = "records",
                 legacy_cursor: int | None = None) -> None:
        if adopt != "records":
            raise ValueError("adopt requires explicit SQLite migration")
        self._closed = False
        self._records: WeakSet[IndexedRecords] = WeakSet()
        super().__init__(provision(path, capacity_bytes, legacy_cursor))

    def close(self) -> None:
        self._closed = True
        for records in self._records:
            records.close()

    def _check_open(self) -> None:
        if self._closed:
            raise RuntimeError("store is closed")

    def clock(self) -> int:
        self._check_open()
        self.receipt = self.store.inspect()
        return super().clock()

    def usage(self) -> tuple[int, int]:
        self._check_open()
        catalog = self.store.read_channel("records", last=0, payload=False)
        return catalog["used"], catalog["capacity"]

    def records(self, *, read_effect: str, write_effect: str, channel: str = "records") -> IndexedRecords:
        self._check_open()
        try:
            records = self.store.records(read_effect=read_effect, write_effect=write_effect, channel=channel)
            self._records.add(records)
            return records
        except StoreConflict as error:
            raise ValueError("channel cannot be claimed for records") from error

    def _rows(self, channel: str, first: int = 0, last: int = (1 << 63) - 1, *,
              key: bytes | None = None, payload: bool = True) -> list[ChannelRow]:
        self._check_open()
        if last < 0:
            return []
        result = self.store.read_channel(channel, max(0, first), last, key=key, payload=payload)
        self.receipt = result["receipt"]
        return result["rows"]

    def read_some(self, channel: str, addresses: Sequence[int]) -> list[tuple[int, bytes]]:
        self._check_open()
        return IndexedChannels(self.store).read_some(channel, addresses)

    def write(self, rows: Sequence[tuple[str, int, bytes, bytes | None]], clock: int, *,
              expire: Mapping[str, int] | None = None, expected_clock: int | None = None) -> None:
        current = self.clock()
        if expected_clock is not None and current != expected_clock:
            raise StoreConflict("working memory clock changed")
        if clock < current:
            raise ValueError("cannot rewind the store clock")
        try:
            super().write(sorted(rows, key=lambda row: row[:2]), clock, expire=expire or {})
        except StoreConflict as error:
            if self.store.inspect() != self.receipt:
                raise
            raise ValueError("invalid page channel or duplicate address") from error

    def check_clock(self, expected_clock: int) -> None:
        self._check_open()
        if self.receipt["clock"] != expected_clock:
            raise StoreConflict("working memory clock changed")

    def advance_encoded(self, names: Sequence[str], limits: array[int], sizes: array[int] | memoryview,
                        payload: bytes | memoryview, *, expected_clock: int | None = None) -> int:
        if expected_clock is None:
            expected_clock = self.clock()
        self.check_clock(expected_clock)
        self.receipt = self.store.advance_encoded(self.receipt, transaction_id(self.receipt), names, limits,
                                                  sizes, payload, _shared=True)
        return self.receipt["clock"]

    def pin(self, channel: str, address: int, pinned: bool, *, before: int | None = None) -> None:
        if self._rows(channel, address, address, payload=False):
            super().pin(channel, address, pinned, before=before)
        elif before is not None:
            self.forget(channel, before)

    def forget(self, channel: str, before: int) -> None:
        self._check_open()
        if before > 0 and self._rows(channel, 0, before - 1, payload=False):
            self.receipt = self.store.forget_channel(self.receipt, transaction_id(self.receipt), channel, before)
