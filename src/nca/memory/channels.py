"""Receipt-bound access to named native pages for interactive working memory."""

from __future__ import annotations

from array import array
from collections.abc import Mapping, Sequence
from secrets import randbits

from nca.memory.indexed import ChannelBatch, ChannelRow, ChannelWrite, IndexedStore, PageReceipt, StoreConflict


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
        return self.clock()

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
