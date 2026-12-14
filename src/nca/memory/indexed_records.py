"""Effect-checked canonical records in the native named store."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from pathlib import Path
from secrets import randbits
from typing import TypedDict

from nca.effects import require_effect
from nca.memory.channels import transaction_id
from nca.memory.indexed import IndexedStore, PageReceipt
from nca.memory.records import MemoryRecord
from nca.objects import Ref


def _number_token(value: float | None) -> bytes:
    if value is None:
        return b"null"
    if isinstance(value, bool):
        return b"true" if value else b"false"
    if isinstance(value, int):
        return int.__repr__(value).encode("ascii")
    return float.__repr__(value).encode("ascii")


def _number_value(token: bytes) -> float:
    if token in (b"true", b"false"):
        return token == b"true"
    value = float(token) if b"." in token or b"e" in token else int(token)
    if _number_token(value) != token:
        raise ValueError("noncanonical memory record number")
    return value


class _Value(TypedDict):
    type_id: bytes
    payload: bytes
    producer: bytes
    observed_at: bytes
    parents: list[bytes]
    confidence: bytes
    supersedes: bytes


def _record(value: _Value) -> MemoryRecord:
    confidence = value["confidence"]
    return MemoryRecord(
        value["type_id"].decode(), value["payload"], value["producer"].decode(),
        _number_value(value["observed_at"]), tuple(parent.decode("ascii") for parent in value["parents"]),
        None if confidence == b"null" else _number_value(confidence),
        value["supersedes"].decode("ascii") or None,
    )


def _check_window(after: int, limit: int) -> None:
    if any(type(value) is not int or not 0 <= value < 1 << 63 for value in (after, limit)):
        raise ValueError("scan cursor and limit must be nonnegative signed integers")


class _Row(TypedDict):
    position: int
    reference: bytes
    encoded: bytes


class _Snapshot(TypedDict):
    receipt: PageReceipt
    used: int
    entries: int
    position: int
    rows: list[_Row]


class IndexedRecords:
    """An interactive record channel. The native store opens a file per operation."""

    def __init__(self, store: IndexedStore, channel: str, read_effect: str, write_effect: str,
                 payload_bytes: int) -> None:
        if not read_effect or not write_effect:
            raise ValueError("memory effect identifiers must be nonempty")
        if type(payload_bytes) is not int or not 0 <= payload_bytes < 1 << 63:
            raise ValueError("invalid record payload budget")
        self.store, self.channel = store, channel
        self.read_effect, self.write_effect = read_effect, write_effect
        self._budget = payload_bytes
        self._closed = False
        while True:
            snapshot = self._read()
            if self._commit(snapshot["receipt"]):
                break

    def close(self) -> None:
        self._closed = True

    def _read(self, reference: Ref | None = None, *, after: int = 0, limit: int = 0) -> _Snapshot:
        if self._closed:
            raise RuntimeError("record channel is closed")
        query = dict(name=self.channel.encode(), reference=b"" if reference is None else reference.encode(),
                     after=after, limit=limit if reference is None else 1)
        try:
            result: _Snapshot = self.store._kernel.read_records(
                self.store._path, query, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        return result

    def _commit(self, receipt: PageReceipt, reference: Ref = "", encoded: bytes = b"", remove: int = 0) -> bool:
        change = dict(name=self.channel.encode(), reference=reference.encode(), encoded=encoded, remove=remove)
        try:
            self.store._kernel.change_record(self.store._path, receipt, transaction_id(receipt),
                                             change, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            if error.code == 3 and self.store.inspect() != receipt:
                return False
            self.store._raise(error.code)
            raise
        return True

    def usage(self) -> tuple[int, int]:
        require_effect(self.read_effect)
        snapshot = self._read()
        return snapshot["used"], snapshot["entries"]

    def scan(self, *, after: int = 0, limit: int) -> tuple[tuple[int, Ref], ...]:
        require_effect(self.read_effect)
        _check_window(after, limit)
        rows = self._read(after=after, limit=limit)["rows"]
        return tuple((row["position"], row["reference"].decode("ascii")) for row in rows)

    def replay(self, *, after: int = 0, limit: int) -> tuple[tuple[int, Ref, MemoryRecord], ...]:
        """Read one verified snapshot page, bounded by count and total encoded body bytes.

        Resume after the last position returned. An oversized first body raises BufferError.
        """
        self._check_reader()
        _check_window(after, limit)
        query = dict(name=self.channel.encode(), reference=b"", after=after, limit=limit)
        try:
            rows = self.store._kernel.replay_records(self.store._path, query, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        return tuple((row["position"], row["reference"].decode("ascii"), _record(row["value"]))
                     for row in rows)

    def _check_reader(self) -> None:
        require_effect(self.read_effect)
        if self._closed:
            raise RuntimeError("record channel is closed")

    def get_many(self, references: Sequence[Ref]) -> Iterator[MemoryRecord]:
        """Yield verified records in request order, including duplicates.

        Each page uses one snapshot and at most payload_bytes encoded body
        bytes. A missing reference raises KeyError at its position. A later
        page may see newer commits. Keep the request sequence stable.
        """
        self._check_reader()
        start, window = 0, len(references)
        while start < len(references):
            requested = [reference.encode() for reference in references[start:start + window]]
            try:
                page = self.store._kernel.lookup_records(
                    self.store._path, self.channel.encode(), requested, self.store._budget, self._budget)
            except self.store._kernel.RootError as error:
                self.store._raise(error.code)
                raise
            for value in page["values"]:
                yield _record(value)
                self._check_reader()
            start += len(page["values"])
            if page["missing"]:
                raise KeyError(references[start])
            window = len(page["values"])
            del page
            if not window:
                raise RuntimeError("native record lookup made no progress")

    def _verified(self, reference: Ref) -> tuple[PageReceipt, _Row, MemoryRecord]:
        if not reference:
            raise KeyError(reference)
        snapshot = self._read(reference)
        if not snapshot["rows"]:
            raise KeyError(reference)
        row = snapshot["rows"][0]
        try:
            value = self.store._kernel.decode_record(row["encoded"])
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        return snapshot["receipt"], row, _record(value)

    def get(self, reference: Ref) -> MemoryRecord:
        require_effect(self.read_effect)
        return self._verified(reference)[2]

    def append(self, record: MemoryRecord) -> Ref:
        return self.append_position(record)[1]

    def append_position(self, record: MemoryRecord) -> tuple[int, Ref]:
        require_effect(self.write_effect)
        if self._closed:
            raise RuntimeError("record channel is closed")
        value = dict(type_id=record.type_id.encode(), payload=record.payload,
                     producer=record.producer.encode(), observed_at=_number_token(record.observed_at),
                     parents=[parent.encode() for parent in record.parents],
                     confidence=_number_token(record.confidence), supersedes=(record.supersedes or "").encode())
        try:
            result = self.store._kernel.append_record(
                self.store._path, self.channel.encode(), randbits(64) or 1, value, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        return result["position"], result["reference"].decode("ascii")

    def remove(self, reference: Ref) -> int:
        require_effect(self.write_effect)
        while True:
            receipt, row, _ = self._verified(reference)
            if self._commit(receipt, reference, row["encoded"], row["position"]):
                return len(row["encoded"]) + len(row["reference"])


def record_store(path: str | Path, *, capacity_bytes: int, read_effect: str, write_effect: str,
                 legacy_cursor: int | None = None) -> IndexedRecords:
    """Provision or reopen the native records channel with a fixed shared capacity.

    Existing SQLite stores require explicit migration. Neither the filename
    suffix nor a missing native extension selects a different backend.
    """
    if legacy_cursor is not None:
        raise ValueError("legacy_cursor requires explicit SQLite migration")
    if type(capacity_bytes) is not int or not 0 <= capacity_bytes < 1 << 63:
        raise ValueError("capacity_bytes must be a nonnegative signed 64-bit size")
    if not read_effect or not write_effect:
        raise ValueError("memory effect identifiers must be nonempty")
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
    return store.records(read_effect=read_effect, write_effect=write_effect)
