"""Effect-checked canonical records in the native named store."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from secrets import randbits
from typing import Literal, TypedDict, TypeVar, overload

from nca.effects import require_effect
from nca.memory.channels import provision, transaction_id
from nca.memory.indexed import IndexedStore, PageReceipt
from nca.memory.records import MemoryRecord
from nca.objects import Ref


def _number_token(value: float | None) -> str:
    if value is None:
        return "null"
    if type(value) is int or type(value) is float:
        return repr(value)
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return int.__repr__(value)
    return float.__repr__(value)


def _number_value(token: bytes) -> float:
    if token in (b"true", b"false"):
        return token == b"true"
    # The native decoder checks canonical integer syntax before returning
    # the token. Only binary float conversion can change its spelling.
    if ord(".") not in token and ord("e") not in token:
        return int(token)
    value = float(token)
    if repr(value).encode("ascii") != token:
        raise ValueError("noncanonical memory record number")
    return value


class _Value(TypedDict):
    type_id: bytes
    payload: bytes
    producer: bytes
    observed_at: bytes
    parents: Sequence[bytes]
    confidence: bytes
    supersedes: bytes


class _Replacement(TypedDict):
    previous: bytes
    value: _Value


def _value(record: MemoryRecord) -> _Value:
    parents = record.parents
    return {
        "type_id": record.type_id.encode(), "payload": record.payload,
        "producer": record.producer.encode(), "observed_at": _number_token(record.observed_at).encode("ascii"),
        "parents": [parent.encode() for parent in parents] if parents else (),
        "confidence": _number_token(record.confidence).encode("ascii"),
        "supersedes": supersedes.encode() if (supersedes := record.supersedes) else b"",
    }


@dataclass(slots=True)
class _PageMetadata:
    """Reuse the last matching metadata on one page, skipping empty ancestry."""

    type_token: bytes | None = None
    producer_token: bytes | None = None
    type_id: str = ""
    producer: str = ""
    time_token: bytes | None = None
    confidence_token: bytes | None = None
    observed_at: float = 0.0
    confidence: float | None = None
    parent_tokens: Sequence[bytes] = ()
    parents: tuple[Ref, ...] = ()
    superseded_token: bytes | None = None
    superseded: Ref | None = None


def _record(value: _Value, metadata: _PageMetadata) -> MemoryRecord:
    observed = value["observed_at"]
    confidence = value["confidence"]
    if observed != metadata.time_token:
        metadata.observed_at = _number_value(observed)
        metadata.time_token = observed
    if confidence != metadata.confidence_token:
        metadata.confidence = None if confidence == b"null" else _number_value(confidence)
        metadata.confidence_token = confidence
    type_id = value["type_id"]
    producer = value["producer"]
    if type_id != metadata.type_token:
        metadata.type_id = type_id.decode()
        metadata.type_token = type_id
    if producer != metadata.producer_token:
        metadata.producer = producer.decode()
        metadata.producer_token = producer
    parents = value["parents"]
    if parents and parents != metadata.parent_tokens:
        # FullRecord verifies every reference as ASCII and checks supersession membership.
        metadata.parents = tuple(map(bytes.decode, parents))
        metadata.parent_tokens = parents
        metadata.superseded_token = None
    supersedes = value["supersedes"]
    if supersedes and supersedes != metadata.superseded_token:
        metadata.superseded = metadata.parents[parents.index(supersedes)]
        metadata.superseded_token = supersedes
    # Only RecordCodec::FullRecord reaches here. The native projection checks
    # canonical types, numeric bounds, producer and ancestry before publication.
    # Each request still gets its own frozen record.
    record = object.__new__(MemoryRecord)
    assign = object.__setattr__
    assign(record, "type_id", metadata.type_id)
    assign(record, "payload", value["payload"])
    assign(record, "producer", metadata.producer)
    assign(record, "observed_at", metadata.observed_at)
    assign(record, "parents", metadata.parents if parents else ())
    assign(record, "confidence", metadata.confidence)
    assign(record, "supersedes", metadata.superseded if supersedes else None)
    return record


def _check_window(after: int, limit: int) -> None:
    if any(type(value) is not int or not 0 <= value < 1 << 63 for value in (after, limit)):
        raise ValueError("scan cursor and limit must be nonnegative signed integers")


_Projection = TypeVar("_Projection")


class _HistoryEvent(TypedDict):
    position: int
    reference: bytes
    value: bytes
    needs_decode: bool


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
            if self._ensure_channel(snapshot["receipt"]):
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

    def _ensure_channel(self, receipt: PageReceipt) -> bool:
        change = dict(name=self.channel.encode(), reference=b"", encoded=b"", remove=0)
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
        metadata = _PageMetadata()
        return tuple((row["position"], row["reference"].decode("ascii"), _record(row["value"], metadata))
                     for row in rows)

    def _selected_page(self, project: Callable[..., _Projection], type_id: str, producer: str,
                       after: int, limit: int, *extra: bytes) -> _Projection:
        self._check_reader()
        _check_window(after, limit)
        query = dict(name=self.channel.encode(), reference=b"", after=after, limit=limit)
        try:
            return project(
                self.store._path, query, type_id, producer, *extra, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise

    def _history_events(self, type_id: str, producer: str, *, after: int, limit: int) -> list[_HistoryEvent]:
        return self._selected_page(self.store._kernel.replay_history, type_id, producer, after, limit)

    def _refresh_history(self, type_id: str, producer: str, cached: Ref, *, after: int,
                         limit: int) -> tuple[list[_HistoryEvent], bool]:
        """Verify the cached reference only when the same snapshot has no new rows."""
        page = self._selected_page(self.store._kernel.refresh_history, type_id, producer, after, limit,
                                   cached.encode("ascii"))
        return page["events"], page["retained"]

    def _replay_payloads(self, type_id: str, producer: str, *, after: int,
                         limit: int) -> Iterator[tuple[int, Ref | None, bytes]]:
        """Read a verified page. A final skipped row advances the cursor without a payload."""
        rows = self._selected_page(self.store._kernel.replay_payloads, type_id, producer, after, limit)
        for row in rows:
            yield row["position"], row["reference"].decode("ascii") if row["matched"] else None, row["payload"]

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
        for page in self._lookup_pages(references, payloads=False):
            metadata = _PageMetadata()
            for value in page:
                yield _record(value, metadata)
                self._check_reader()

    def get_payloads(self, references: Sequence[Ref]) -> Iterator[bytes]:
        """Read verified payloads in get_many order with the same page limits."""
        for page in self._lookup_pages(references, payloads=True):
            for value in page:
                yield value
                self._check_reader()

    def payload_pages(self, references: Sequence[Ref]) -> Iterator[Sequence[bytes]]:
        """Yield verified payloads in bounded pages, checking read access on each resume."""
        for page in self._lookup_pages(references, payloads=True):
            yield page
            self._check_reader()

    def _payload_columns(self, references: tuple[Ref, ...], left: slice, right: slice, left_start: int,
                         right_start: int) -> Iterator[tuple[bytes, array[int], bytes, array[int]] | None]:
        """Project two nonempty windows per record. None denotes an empty selection."""
        self._check_reader()
        kernel = self.store._kernel
        if not hasattr(kernel, "lookup_columns"):
            raise RuntimeError("payload projections require a rebuilt indexed_pages extension")
        maximum = (1 << 63) - 1
        first = dict(first=left.start or 0, stop=left.stop or maximum, start=left_start)
        second = dict(first=right.start or 0, stop=right.stop or maximum, start=right_start)
        shared = first == second
        start, window = 0, len(references)
        plain_tuple = False
        while start < len(references):
            keys = references[start:start + window]
            requested: tuple[str, ...] | tuple[bytes, ...]
            if plain_tuple or all(type(key) is str for key in keys):
                plain_tuple = plain_tuple or (type(references) is tuple and keys is references)
                requested = keys
            else:
                requested = tuple(key.encode() for key in keys)
            left_ends = array("q", [0]) * len(keys)
            right_ends = array("q") if shared else array("q", [0]) * len(keys)
            try:
                page = kernel.lookup_columns(self.store._path, self.channel.encode(), requested,
                                             first, second, left_ends, right_ends, self.store._budget, self._budget)
            except kernel.RootError as error:
                self.store._raise(error.code)
                raise
            if page["empty"]:
                yield None
                return
            window = page["count"]
            if window:
                del left_ends[window:]
                if shared:
                    right_ends = left_ends
                else:
                    del right_ends[window:]
                first["start"], second["start"] = left_ends[-1], right_ends[-1]
                yield page["left"], left_ends, page["left"] if shared else page["right"], right_ends
                self._check_reader()
                start += window
            if page["missing"]:
                raise KeyError(references[start])
            if not window or not page["next_window"]:
                raise RuntimeError("native record lookup made no progress")
            window = page["next_window"]
            del page

    @overload
    def _lookup_pages(self, references: Sequence[Ref], *, payloads: Literal[True]) -> Iterator[Sequence[bytes]]: ...

    @overload
    def _lookup_pages(self, references: Sequence[Ref], *, payloads: Literal[False]) -> Iterator[Sequence[_Value]]: ...

    def _lookup_pages(self, references: Sequence[Ref], *, payloads: bool) -> Iterator[Sequence[bytes] | Sequence[_Value]]:
        self._check_reader()
        kernel = self.store._kernel
        start, window = 0, len(references)
        plain_tuple = False
        while start < len(references):
            keys = tuple(references[start:start + window])
            # Scalar reads call encode(), which a string subclass can override.
            requested: tuple[str, ...] | tuple[bytes, ...]
            # A full slice of a plain tuple covers every later request window.
            if plain_tuple or all(type(key) is str for key in keys):
                plain_tuple = plain_tuple or (type(references) is tuple and keys is references)
                lookup = kernel.lookup_text_payloads if payloads else kernel.lookup_text_records
                requested = keys
            else:
                lookup = kernel.lookup_payloads if payloads else kernel.lookup_records
                requested = tuple(key.encode() for key in keys)
            try:
                page = lookup(
                    self.store._path, self.channel.encode(), requested, self.store._budget, self._budget)
            except self.store._kernel.RootError as error:
                self.store._raise(error.code)
                raise
            window = len(page["values"])
            if window:
                yield page["values"]
            start += window
            if page["missing"]:
                raise KeyError(references[start])
            if not window or not page["next_window"]:
                raise RuntimeError("native record lookup made no progress")
            window = page["next_window"]
            del page

    def get(self, reference: Ref) -> MemoryRecord:
        require_effect(self.read_effect)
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
        return _record(value, _PageMetadata())

    def append(self, record: MemoryRecord) -> Ref:
        return self.append_position(record)[1]

    def append_position(self, record: MemoryRecord) -> tuple[int, Ref]:
        require_effect(self.write_effect)
        if self._closed:
            raise RuntimeError("record channel is closed")
        value = _value(record)
        try:
            result = self.store._kernel.append_record(
                self.store._path, self.channel.encode(), randbits(64) or 1, value, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        return result["position"], result["reference"].decode("ascii")

    def append_many(self, records: Sequence[MemoryRecord]) -> tuple[tuple[int, Ref], ...]:
        """Pack first, then admit in order. Each fresh record commits independently."""
        require_effect(self.write_effect)
        if self._closed:
            raise RuntimeError("record channel is closed")
        # Borrow plain UTF-8 fields and payloads. Custom encoders retain
        # their scalar semantics, including failures before publication.
        values = [
            {"type_id": item.type_id, "payload": item.payload, "producer": item.producer,
             "observed_at": _number_token(item.observed_at),
             "parents": [parent.encode() for parent in item.parents] if item.parents else (),
             "confidence": _number_token(item.confidence),
             "supersedes": item.supersedes.encode() if item.supersedes else b""}
            if type(item.type_id) is str and type(item.producer) is str else _value(item)
            for item in records
        ]
        try:
            results = self.store._kernel.append_record_columns(
                self.store._path, self.channel.encode(), randbits(63) or 1, values,
                self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        return tuple(zip(results["positions"], map(bytes.decode, results["references"]), strict=True))

    def bind_append(self, records: Sequence[MemoryRecord]) -> Callable[[], tuple[tuple[int, Ref], ...]]:
        """Encode fixed inputs once. Each call verifies and admits them against the live store."""
        try:
            batch = self.store._kernel.bind_records([_value(item) for item in records], self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        ends = array("Q", batch["ends"])
        keys: bytes = batch["references"]
        payload: bytes = batch["payload"]
        references = tuple(keys[i:i + 71].decode("ascii") for i in range(0, len(keys), 71))

        def append() -> tuple[tuple[int, Ref], ...]:
            require_effect(self.write_effect)
            if self._closed:
                raise RuntimeError("record channel is closed")
            try:
                positions = self.store._kernel.append_bound_records(
                    self.store._path, self.channel.encode(), randbits(63) or 1, ends, keys, payload,
                    self.store._budget, self._budget)
            except self.store._kernel.RootError as error:
                self.store._raise(error.code)
                raise
            return tuple(zip(positions, references, strict=True))

        return append

    def replace_many(self, requests: Sequence[tuple[Ref, MemoryRecord]]) -> tuple[tuple[int, int, Ref], ...]:
        """Remove then append in order, returning released bytes, position and reference.

        Each operation publishes separately. On failure earlier publications remain,
        including a removal if its following append fails. Packing precedes all edits.
        """
        require_effect(self.write_effect)
        if self._closed:
            raise RuntimeError("record channel is closed")
        packed: list[_Replacement] = [
            {"previous": previous.encode(), "value": _value(item)} for previous, item in requests
        ]
        try:
            results = self.store._kernel.replace_records(
                self.store._path, self.channel.encode(), randbits(63) or 1, packed,
                self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        if len(results) < len(packed):
            raise KeyError(packed[len(results)]["previous"].decode())
        return tuple((row["released"], row["position"], row["reference"].decode("ascii")) for row in results)

    def evict_ordered(self, references: Sequence[Ref], guard: frozenset[Ref], *,
                      forced: bool, needed: int | None) -> tuple[tuple[Ref, ...], int, tuple[Ref, ...]]:
        """Process distinct candidates in order, preserving individual commits.

        Stop at the byte target or first missing reference. A protected-only
        request needs no write authority because it never accesses storage.
        """
        removed: list[Ref] = []
        freed, kept = self.evict_ordered_into(references, guard, removed, forced=forced, needed=needed)
        return tuple(removed), freed, kept

    def evict_ordered_into(self, references: Sequence[Ref], guard: frozenset[Ref], removed: list[Ref], *,
                           forced: bool, needed: int | None) -> tuple[int, tuple[Ref, ...]]:
        """Append confirmed removals to the caller's list even if a later candidate fails."""
        kept: list[Ref] = []
        freed = 0
        # Bound temporary bindings and native call-arena lifetimes. Each page
        # starts with the remaining target, even if its predecessor freed zero.
        page = 128
        for start in range(0, len(references), page):
            if needed is not None and freed >= needed:
                break
            window = references[start:start + page]
            if not forced and guard.issuperset(window):
                kept.extend(window)
                continue
            require_effect(self.write_effect)
            if self._closed:
                raise RuntimeError("record channel is closed")
            # Borrow each UTF-8 key with its own length. Keep custom encoders
            # on the structured path for nonstandard reference objects.
            plain = all(type(ref) is str for ref in window)
            maximum = (1 << 64) - 1
            target = maximum if needed is None else min(needed - freed, maximum)
            charges = array("Q", [0]) * len(window)
            try:
                if plain:
                    flags = bytes(map(guard.__contains__, window)) if guard else bytes(len(window))
                    summary = self.store._kernel.evict_text_summary(
                        self.store._path, self.channel.encode(), randbits(63) or 1,
                        window, flags, target, forced, charges,
                        self.store._budget, self._budget)
                    processed = summary["processed"]
                    released = summary["released"]
                    if released == maximum:
                        released = sum(charges)
                    all_removed = summary["removed"] == processed
                else:
                    # Fixed-width subclasses previously travelled through str.join,
                    # which uses their underlying text even with an encode override.
                    fixed = all(len(ref) == 71 and ref.isascii() for ref in window)
                    requests = [{"reference": str.encode(ref) if fixed else ref.encode(),
                                 "protected": ref in guard} for ref in window]
                    processed = self.store._kernel.evict_records_into(
                        self.store._path, self.channel.encode(), randbits(63) or 1, requests,
                        target, forced, charges, self.store._budget, self._budget)
                    released = sum(charges)
                    all_removed = False
            except self.store._kernel.RootError as error:
                removed.extend(ref for ref, charge in zip(window, charges, strict=True) if charge)
                self.store._raise(error.code)
                raise
            if all_removed:
                removed.extend(window[:processed])
            else:
                for index in range(processed):
                    (removed if charges[index] else kept).append(window[index])
            if processed < len(window) and released < target:
                raise KeyError(window[processed])
            freed += released
        return freed, tuple(kept)

    def remove(self, reference: Ref) -> int:
        require_effect(self.write_effect)
        if not reference:
            raise KeyError(reference)
        if self._closed:
            raise RuntimeError("record channel is closed")
        try:
            released: int = self.store._kernel.remove_record(
                self.store._path, self.channel.encode(), reference.encode(), randbits(64) or 1,
                self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.code)
            raise
        if not released:
            raise KeyError(reference)
        return released


def record_store(path: str | Path, *, capacity_bytes: int, read_effect: str, write_effect: str,
                 legacy_cursor: int | None = None) -> IndexedRecords:
    """Provision or reopen the native records channel with a fixed shared capacity.

    Existing SQLite stores require explicit migration. Neither the filename
    suffix nor a missing native extension selects a different backend.
    """
    return MemoryStore(path, capacity_bytes=capacity_bytes, read_effect=read_effect,
                       write_effect=write_effect, legacy_cursor=legacy_cursor)


class MemoryStore(IndexedRecords):
    """The default record channel in a native named store."""

    def __init__(self, path: str | Path, *, capacity_bytes: int, read_effect: str,
                 write_effect: str, legacy_cursor: int | None = None) -> None:
        if not read_effect or not write_effect:
            raise ValueError("memory effect identifiers must be nonempty")
        store = provision(path, capacity_bytes, legacy_cursor)
        super().__init__(store, "records", read_effect, write_effect, 64 << 20)
