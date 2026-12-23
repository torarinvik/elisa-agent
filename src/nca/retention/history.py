"""Bounded, context-scoped acquisition history over host-provisioned memory.

The host must reserve this producer/type pair for trusted history writers.
Context identifiers version the distribution, loss/agreement, key semantics
and deterministic predictor family; Python cannot verify that meaning.
Eviction may lose optimization, but never resets the backend's spending clock.
Store durability and fresh UUIDs are backend/identity assumptions.
"""

from __future__ import annotations

import json
import uuid
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import asdict
from fractions import Fraction

from nca.abi import Contract, TypeId
from nca.memory import IndexedRecords, MemoryBackend, MemoryRecord
from nca.memory.indexed_records import _HistoryEvent
from nca.objects import Ref, canonical
from nca.retention.reference import kernel
from nca.retention.screening import ScreenResult


class _Refusals(Mapping[bytes, Ref]):
    """The records of the refusals used last, at most a stated number, the one used longest ago first."""

    def __init__(self, most: int) -> None:
        self._kernel = kernel()
        self._kept = self._kernel.open_refusals(most)

    def note(self, key: bytes, reference: Ref) -> None:
        self._kernel.note_refusal(self._kept, key, reference.encode("ascii"))

    def use(self, key: bytes, present: bool) -> bool:
        """Count a known refusal as used, or forget one whose record is gone, and say whether it stands."""
        (self._kernel.use_refusal if present else self._kernel.drop_refusal)(self._kept, key)
        return present

    def __getitem__(self, key: bytes) -> Ref:
        found = bytes(self._kernel.refusal_record(self._kept, key))
        if not found:
            raise KeyError(key)
        return found.decode("ascii")

    def __iter__(self) -> Iterator[bytes]:
        return map(bytes, self._kernel.refusal_keys(self._kept))

    def __len__(self) -> int:
        return len(self._kernel.refusal_keys(self._kept))


class AcquisitionHistory:
    """Serialized host history with a bounded incremental refusal index.

    Each lookup scans at most ``entries`` new records and caches at most that
    many refusals. A lagging or evicted index can miss a refusal and retry;
    retries always reserve fresh spending positions. No implementation or
    training failure is remembered as an impossible contract. Never restore
    an older database snapshot into the same statistical experiment. All tests
    in one confidence family must share one non-rewinding backend; a new
    database starts a new budget. Contexts also version any implicit slot
    bindings or other inputs affecting the task distribution.
    """

    def __init__(self, memory: MemoryBackend, *, context: str, type_id: TypeId,
                 producer: str, entries: int) -> None:
        if not context or not producer:
            raise ValueError("history needs nonempty context and producer identifiers")
        if isinstance(entries, bool) or not isinstance(entries, int) or entries < 1:
            raise ValueError("history index capacity must be a positive integer")
        self.memory, self.context = memory, context
        self.type_id, self.producer, self.entries = type_id, producer, entries
        self._cursor = 0
        self._compatibility_reads = 0
        self._index = _Refusals(entries)

    def key(self, contract: Contract, tolerance: float, confidence: float,
            screening: Fraction | None) -> bytes:
        return canonical({"version": 1, "context": self.context, "contract": asdict(contract),
                          "tolerance": float(tolerance).hex(),
                          "confidence": float(confidence).hex(), "screening": str(screening)})

    def _read_payload(self, reference: Ref, payload: bytes) -> None:
        data = json.loads(payload)
        if data.get("kind") == "refusal":
            self._index.note(bytes.fromhex(data["key"]), reference)

    def _consume_history_events(self, events: Sequence[_HistoryEvent]) -> None:
        for event in events:
            self._cursor = event["position"]
            if event["reference"]:
                reference = event["reference"].decode("ascii")
                if event["needs_decode"]:
                    self._compatibility_reads += 1
                    self._read_payload(reference, event["value"])
                else:
                    self._index.note(event["value"], reference)

    def _refresh_index(self, key: bytes) -> bool | None:
        """Return a verified answer for an unchanged index, or None to check the updated index."""
        if isinstance(self.memory, IndexedRecords):
            cached = self._index.get(key)
            if cached is None:
                events = self.memory._history_events(self.type_id, self.producer, after=self._cursor, limit=self.entries)
            else:
                events, retained = self.memory._refresh_history(
                    self.type_id, self.producer, cached, after=self._cursor, limit=self.entries)
                if not events:
                    return self._index.use(key, retained)
            self._consume_history_events(events)
            return None
        for position, reference in self.memory.scan(after=self._cursor, limit=self.entries):
            self._cursor = position
            try:
                record = self.memory.get(reference)
            except KeyError:  # Concurrent eviction can only lose an optimization.
                continue
            if record.type_id == self.type_id and record.producer == self.producer:
                self._read_payload(reference, record.payload)
        return None

    def refused(self, key: bytes) -> bool:
        retained = self._refresh_index(key)
        if retained is not None:
            return retained
        return self._cached_refusal(key)

    def _cached_refusal(self, key: bytes) -> bool:
        cached = self._index.get(key)
        if cached is None:
            return False
        try:
            self.memory.get(cached)
        except KeyError:
            return self._index.use(key, False)
        return self._index.use(key, True)

    def refused_many(self, keys: Sequence[bytes]) -> tuple[bool, ...]:
        """Refresh one history page, then verify the requested keys together when current."""
        requested = tuple(keys)
        if requested and isinstance(self.memory, IndexedRecords):
            events, retained = self.memory._refresh_history_batch(
                self.type_id, self.producer, tuple(self._index.get(key, "") for key in requested),
                after=self._cursor, limit=self.entries)
            if events:
                self._consume_history_events(events)
                checked = self.memory._retained_at_cursor(
                    tuple(self._index.get(key, "") for key in requested), after=self._cursor)
                if checked is None:
                    # The first key has already consumed its page. Later keys
                    # each advance at their own position in the request.
                    return (self._cached_refusal(requested[0]), *(self.refused(key) for key in requested[1:]))
                retained = checked
            for key, present in zip(requested, retained, strict=True):
                self._index.use(key, bool(present))
            return tuple(map(bool, retained))
        return tuple(self.refused(key) for key in requested)

    def reserve(self, key: bytes) -> tuple[int, Ref]:
        """Commit before sampling: a crash consumes, rather than reuses, a level."""
        payload = canonical({"kind": "attempt", "key": key.hex(), "nonce": uuid.uuid4().hex})
        position, reference = self.memory.append_position(
            MemoryRecord(self.type_id, payload, self.producer, 0.0))
        return position - 1, reference

    def remember(self, key: bytes, ticket: Ref, result: ScreenResult) -> Ref:
        if not result.rejected:
            raise ValueError("only a rejecting screen can establish a refusal")
        payload = canonical({"kind": "refusal", "key": key.hex(), "cases": result.cases,
                             "pairs": result.pairs, "threshold": result.threshold,
                             "level": str(result.level)})
        reference = self.memory.append(MemoryRecord(
            self.type_id, payload, self.producer, 0.0, parents=(ticket,)))
        self._index.note(key, reference)
        return reference
