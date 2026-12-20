"""Effect-checked canonical records in the native named store."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Iterator, Sequence
from pathlib import Path
from secrets import randbits
from typing import Literal, TypedDict, TypeVar, overload

from nca.effects import require_effect
from nca.memory import _record_codec as codec
from nca.memory.channels import provision, transaction_id
from nca.memory.indexed import IndexedStore, PageReceipt
from nca.memory.records import MemoryRecord
from nca.objects import Ref


def _check_window(after: int, limit: int) -> None:
    if any(type(value) is not int or not 0 <= value < 1 << 63 for value in (after, limit)):
        raise ValueError("scan cursor and limit must be nonnegative signed integers")


def _payload_window(part: slice, start: int = 0) -> dict[str, int]:
    return dict(first=part.start or 0, stop=(1 << 63) - 1 if part.stop is None else part.stop, start=start)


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
            snapshot = self._read(self.channel.encode())
            if self._ensure_channel(snapshot["receipt"]):
                break

    def close(self) -> None:
        self._closed = True

    def _read(self, name: bytes, reference: bytes = b"", *, after: int = 0, limit: int = 0) -> _Snapshot:
        query = dict(name=name, reference=reference, after=after, limit=limit)
        try:
            result: _Snapshot = self.store._kernel.read_records(
                self.store._path, query, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        return result

    def _ensure_channel(self, receipt: PageReceipt) -> bool:
        change = dict(name=self.channel.encode(), reference=b"", encoded=b"", remove=0)
        try:
            self.store._kernel.change_record(self.store._path, receipt, transaction_id(receipt),
                                             change, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            if error.variant == "Conflict" and self.store.inspect() != receipt:
                return False
            self.store._raise(error.variant)
            raise
        return True

    def usage(self) -> tuple[int, int]:
        require_effect(self.read_effect)
        snapshot = self._read(self._reader_name())
        return snapshot["used"], snapshot["entries"]

    def scan(self, *, after: int = 0, limit: int) -> tuple[tuple[int, Ref], ...]:
        require_effect(self.read_effect)
        _check_window(after, limit)
        rows = self._read(self._reader_name(), after=after, limit=limit)["rows"]
        return tuple((row["position"], row["reference"].decode("ascii")) for row in rows)

    def replay(self, *, after: int = 0, limit: int) -> tuple[tuple[int, Ref, MemoryRecord], ...]:
        """Read one verified snapshot page, bounded by count and total encoded body bytes.

        Resume after the last position returned. An oversized first body raises BufferError.
        """
        self._check_reader()
        _check_window(after, limit)
        query = dict(name=self._reader_name(), reference=b"", after=after, limit=limit)
        try:
            rows = self.store._kernel.replay_records(self.store._path, query, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        metadata = codec.PageMetadata()
        return tuple((row["position"], row["reference"].decode("ascii"), codec.record(row["value"], metadata))
                     for row in rows)

    def _selected_page(self, project: Callable[..., _Projection], type_id: str, producer: str,
                       after: int, limit: int, *extra: bytes) -> _Projection:
        self._check_reader()
        _check_window(after, limit)
        query = dict(name=self._reader_name(), reference=b"", after=after, limit=limit)
        try:
            return project(
                self.store._path, query, type_id, producer, *extra, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise

    def _history_events(self, type_id: str, producer: str, *, after: int, limit: int) -> list[_HistoryEvent]:
        return self._selected_page(self.store._kernel.replay_history, type_id, producer, after, limit)

    def _refresh_history(self, type_id: str, producer: str, cached: Ref, *, after: int,
                         limit: int) -> tuple[list[_HistoryEvent], bool]:
        """Verify the cached reference only when the same snapshot has no new rows."""
        page = self._selected_page(self.store._kernel.refresh_history, type_id, producer, after, limit,
                                   cached.encode("ascii"))
        return page["events"], page["retained"]

    def _refresh_history_batch(self, type_id: str, producer: str, references: tuple[Ref, ...], *,
                               after: int, limit: int) -> tuple[list[_HistoryEvent], bytearray]:
        """Return new events or ordered retention flags from the same snapshot."""
        _check_window(after, limit)
        retained = bytearray(len(references))
        query = dict(name=self._reader_name(), reference=b"", after=after, limit=limit)
        try:
            events: list[_HistoryEvent] = self.store._kernel.refresh_history_batch(
                self.store._path, query, type_id, producer, references, retained, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        return events, retained

    def _retained_at_cursor(self, references: tuple[Ref, ...], *, after: int) -> bytearray | None:
        """Return flags for an unchanged cursor in one native snapshot."""
        _check_window(after, 1)
        retained = bytearray(len(references))
        try:
            if self.store._kernel.retained_at_cursor(self.store._path, self._reader_name(), after,
                                                      references, retained, self.store._budget, self._budget):
                return retained
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        return None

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

    def _check_writer(self) -> None:
        require_effect(self.write_effect)
        if self._closed:
            raise RuntimeError("record channel is closed")

    # Encoding a reference, a field or the channel itself can run Python.
    # Check again after packing, immediately before handing off to Elisa.
    def _reader_name(self) -> bytes:
        name = self.channel.encode()
        self._check_reader()
        return name

    def _projection_source(self, left: slice, right: slice, page_cases: int) -> dict[str, object]:
        """Describe bounded native reads after checking this channel's read capability."""
        return dict(path=self.store._path, inputs=_payload_window(left), labels=_payload_window(right),
                    directory_bytes=self.store._budget, page_bytes=self._budget, page_cases=page_cases,
                    channel=self._reader_name())

    def _writer_name(self) -> bytes:
        name = self.channel.encode()
        self._check_writer()
        return name

    def get_many(self, references: Sequence[Ref]) -> Iterator[MemoryRecord]:
        """Yield verified records in request order, including duplicates.

        Each page uses one snapshot and at most payload_bytes encoded body
        bytes. A missing reference raises KeyError at its position. A later
        page may see newer commits. Keep the request sequence stable.
        """
        for page in self._lookup_pages(references, payloads=False):
            for record in page:
                yield record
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
        first = _payload_window(left, left_start)
        second = _payload_window(right, right_start)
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
                page = kernel.lookup_columns(self.store._path, self._reader_name(), requested,
                                             first, second, left_ends, right_ends, self.store._budget, self._budget)
            except kernel.RootError as error:
                self.store._raise(error.variant)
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
    def _lookup_pages(self, references: Sequence[Ref], *, payloads: Literal[False]) -> Iterator[Iterator[MemoryRecord]]: ...

    def _lookup_pages(self, references: Sequence[Ref], *, payloads: bool) -> Iterator[Sequence[bytes] | Iterator[MemoryRecord]]:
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
                lookup = kernel.lookup_text_payloads if payloads else kernel.lookup_record_runs
                requested = keys
            else:
                lookup = kernel.lookup_payloads if payloads else kernel.lookup_records
                requested = tuple(key.encode() for key in keys)
            try:
                page = lookup(
                    self.store._path, self._reader_name(), requested, self.store._budget, self._budget)
            except self.store._kernel.RootError as error:
                self.store._raise(error.variant)
                raise
            window = len(page["values"])
            if window:
                if payloads:
                    yield page["values"]
                elif "runs" in page:
                    yield codec.run_records(page["values"], page["runs"])
                else:
                    metadata = codec.PageMetadata()
                    yield (codec.record(value, metadata) for value in page["values"])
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
        self._check_reader()
        key = reference.encode()
        # Empty references select a metadata scan in the native protocol.
        if not key:
            raise KeyError(reference)
        snapshot = self._read(self._reader_name(), key, limit=1)
        if not snapshot["rows"]:
            raise KeyError(reference)
        row = snapshot["rows"][0]
        try:
            value = self.store._kernel.decode_record(row["encoded"])
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        return codec.record(value, codec.PageMetadata())

    def append(self, record: MemoryRecord) -> Ref:
        return self.append_position(record)[1]

    def append_position(self, record: MemoryRecord) -> tuple[int, Ref]:
        self._check_writer()
        value = codec.value(record)
        try:
            result = self.store._kernel.append_record(
                self.store._path, self._writer_name(), randbits(64) or 1, value, self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        return result["position"], result["reference"].decode("ascii")

    def append_many(self, records: Sequence[MemoryRecord]) -> tuple[tuple[int, Ref], ...]:
        """Pack first, then admit in order. Each fresh record commits independently."""
        self._check_writer()
        # Borrow plain UTF-8 fields and payloads. Custom encoders retain
        # their scalar semantics, including failures before publication.
        values = [
            {"type_id": item.type_id, "payload": item.payload, "producer": item.producer,
             "observed_at": codec.number_token(item.observed_at),
             "parents": [parent.encode() for parent in item.parents] if item.parents else (),
             "confidence": codec.number_token(item.confidence),
             "supersedes": item.supersedes.encode() if item.supersedes else b""}
            if type(item.type_id) is str and type(item.producer) is str else codec.value(item)
            for item in records
        ]
        try:
            results = self.store._kernel.append_record_columns(
                self.store._path, self._writer_name(), randbits(63) or 1, values,
                self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        return tuple(zip(results["positions"], map(bytes.decode, results["references"]), strict=True))

    def bind_append(self, records: Sequence[MemoryRecord]) -> Callable[[], tuple[tuple[int, Ref], ...]]:
        """Encode fixed inputs once. Each call verifies and admits them against the live store."""
        try:
            batch = self.store._kernel.bind_records([codec.value(item) for item in records], self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
            raise
        ends = array("Q", batch["ends"])
        keys: bytes = batch["references"]
        payload: bytes = batch["payload"]
        references = tuple(keys[i:i + 71].decode("ascii") for i in range(0, len(keys), 71))

        def append() -> tuple[tuple[int, Ref], ...]:
            self._check_writer()
            try:
                positions = self.store._kernel.append_bound_records(
                    self.store._path, self._writer_name(), randbits(63) or 1, ends, keys, payload,
                    self.store._budget, self._budget)
            except self.store._kernel.RootError as error:
                self.store._raise(error.variant)
                raise
            return tuple(zip(positions, references, strict=True))

        return append

    def replace_many(self, requests: Sequence[tuple[Ref, MemoryRecord]]) -> tuple[tuple[int, int, Ref], ...]:
        """Remove then append in order, returning released bytes, position and reference.

        Each operation publishes separately. On failure earlier publications remain,
        including a removal if its following append fails. Packing precedes all edits.
        """
        self._check_writer()
        packed: list[codec.Replacement] = [
            {"previous": previous.encode(), "value": codec.value(item)} for previous, item in requests
        ]
        try:
            results = self.store._kernel.replace_records(
                self.store._path, self._writer_name(), randbits(63) or 1, packed,
                self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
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
            self._check_writer()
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
                        self.store._path, self._writer_name(), randbits(63) or 1,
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
                        self.store._path, self._writer_name(), randbits(63) or 1, requests,
                        target, forced, charges, self.store._budget, self._budget)
                    released = sum(charges)
                    all_removed = False
            except self.store._kernel.RootError as error:
                removed.extend(ref for ref, charge in zip(window, charges, strict=True) if charge)
                self.store._raise(error.variant)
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
        key = reference.encode()
        try:
            released: int = self.store._kernel.remove_record(
                self.store._path, self._writer_name(), key, randbits(64) or 1,
                self.store._budget, self._budget)
        except self.store._kernel.RootError as error:
            self.store._raise(error.variant)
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
