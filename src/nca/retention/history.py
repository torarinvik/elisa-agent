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
from collections import OrderedDict
from collections.abc import Sequence
from dataclasses import asdict
from fractions import Fraction

from nca.abi import Contract, TypeId
from nca.memory import IndexedRecords, MemoryBackend, MemoryRecord
from nca.memory.indexed_records import _HistoryEvent
from nca.objects import Ref, canonical
from nca.retention.screening import ScreenResult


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
        self._index: OrderedDict[bytes, Ref] = OrderedDict()

    def key(self, contract: Contract, tolerance: float, confidence: float,
            screening: Fraction | None) -> bytes:
        return canonical({"version": 1, "context": self.context, "contract": asdict(contract),
                          "tolerance": float(tolerance).hex(),
                          "confidence": float(confidence).hex(), "screening": str(screening)})

    def _index_refusal(self, key: bytes, reference: Ref) -> None:
        self._index[key] = reference
        self._index.move_to_end(key)
        while len(self._index) > self.entries:
            self._index.popitem(last=False)

    def _read_payload(self, reference: Ref, payload: bytes) -> None:
        data = json.loads(payload)
        if data.get("kind") == "refusal":
            self._index_refusal(bytes.fromhex(data["key"]), reference)

    def _consume_history_events(self, events: Sequence[_HistoryEvent]) -> None:
        for event in events:
            self._cursor = event["position"]
            if event["reference"]:
                reference = event["reference"].decode("ascii")
                if event["needs_decode"]:
                    self._compatibility_reads += 1
                    self._read_payload(reference, event["value"])
                else:
                    self._index_refusal(event["value"], reference)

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
                    if retained:
                        self._index.move_to_end(key)
                    else:
                        del self._index[key]
                    return retained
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
            del self._index[key]
            return False
        self._index.move_to_end(key)
        return True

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
                if present:
                    self._index.move_to_end(key)
                else:
                    self._index.pop(key, None)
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
        self._index_refusal(key, reference)
        return reference
