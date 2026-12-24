"""Bounded, context-scoped acquisition history in a channel of a native store.

The host must reserve this producer/type pair for trusted history writers.
Context identifiers version the distribution, loss/agreement, key semantics
and deterministic predictor family; Python cannot verify that meaning.
Eviction may lose optimization, but never resets the store's spending clock.
Store durability and fresh nonces are identity assumptions.
"""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from fractions import Fraction
from itertools import accumulate, chain
from typing import NoReturn

from nca.abi import Contract, TypeId, canonical_type
from nca.held import Held, check_methods
from nca.memory import IndexedRecords, MemoryBackend
from nca.objects import Ref
from nca.retention.screening import ScreenResult


class AcquisitionHistory(Held, settled=("entries", "memory", "producer", "type_id")):
    """Serialized host history with a bounded incremental refusal index, which Elisa keeps.

    Each lookup reads at most ``entries`` new records for each key asked and
    knows at most that many refusals. A lagging or evicted index can miss a
    refusal and retry; retries always reserve fresh spending positions. No
    implementation or training failure is remembered as an impossible contract.
    Never restore an older snapshot into the same statistical experiment. All
    tests in one confidence family must share one non-rewinding store; a new
    store starts a new budget. Contexts also version any implicit slot bindings
    or other inputs affecting the task distribution.
    """

    def __init__(self, memory: MemoryBackend, *, context: str, type_id: TypeId,
                 producer: str, entries: int) -> None:
        if not isinstance(memory, IndexedRecords):
            raise TypeError("an acquisition history is kept in the records of a native store")
        check_methods(memory, IndexedRecords, "append", "append_position", "get", "scan")
        if not context or not producer:
            raise ValueError("history needs nonempty context and producer identifiers")
        if isinstance(entries, bool) or not isinstance(entries, int) or entries < 1:
            raise ValueError("history index capacity must be a positive integer")
        if canonical_type(type_id) != type_id:
            raise ValueError("memory type identifier must be canonical")
        self.memory, self.context = memory, context
        self.type_id, self.producer, self.entries = type_id, producer, entries
        self._kernel = memory.store._kernel
        self._kept = self._kernel.open_history(memory.store._path, memory.channel, type_id, producer, entries,
                                               memory.store._budget, memory._budget)

    @property
    def position(self) -> int:
        """The position of the last record that was read."""
        return int(self._kernel.history_position(self._kept))

    @property
    def refusals(self) -> dict[bytes, Ref]:
        """The records of the refusals that are known, the one used longest ago first."""
        return {row["key"]: row["reference"].decode("ascii") for row in self._kernel.history_known(self._kept)}

    def key(self, contract: Contract, tolerance: float, confidence: float,
            screening: Fraction | None) -> bytes:
        """The bytes that an attempt at a contract is filed under, with all that its decision rests on."""
        slots = [dict(inputs=inputs, output=output) for inputs, output in contract.slots]
        terms = dict(context=self.context, contract=dict(inputs=contract.inputs, output=contract.output, slots=slots),
                     marks=contract.relevant, tolerance=float(tolerance), confidence=float(confidence),
                     screening="" if screening is None else str(screening))
        try:
            return bytes(self._kernel.history_key(terms))
        except self._kernel.RootError as error:
            raise ValueError("an attempt rests on finite rates and on a screen's part of them as a fraction") from error

    def _failed(self, error: Exception) -> NoReturn:
        self.memory.store._raise(error.variant)  # type: ignore[attr-defined]
        raise error

    def refused(self, key: bytes) -> bool:
        """Whether a refusal of the key stands, after a look at one page of new records."""
        self.memory._check_reader()
        try:
            return bool(self._kernel.history_refuses(self._kept, key))
        except self._kernel.RootError as error:
            self._failed(error)

    def refused_many(self, keys: Sequence[bytes]) -> tuple[bool, ...]:
        """Whether each key's refusal stands, all in one snapshot, after a look at up to one page of new records a key."""
        self.memory._check_reader()
        answers = bytearray(len(keys))
        try:
            self._kernel.history_refused(self._kept, b"".join(keys), array("q", accumulate(map(len, keys))), answers)
        except self._kernel.RootError as error:
            self._failed(error)
        return tuple(map(bool, answers))

    def reserve(self, key: bytes) -> tuple[int, Ref]:
        """Commit before sampling: a crash consumes, rather than reuses, a level."""
        self.memory._check_writer()
        try:
            attempt = self._kernel.history_attempt(self._kept, key)
        except self._kernel.RootError as error:
            self._failed(error)
        return attempt["decision"], attempt["reference"].decode("ascii")

    def remember(self, key: bytes, ticket: Ref, result: ScreenResult) -> Ref:
        if not result.rejected:
            raise ValueError("only a rejecting screen can establish a refusal")
        self.memory._check_writer()
        finding = dict(cases=result.cases, pairs=array("Q", chain.from_iterable(result.pairs)),
                       threshold=result.threshold, level=str(result.level))
        try:
            reference: bytes = self._kernel.history_remember(self._kept, key, ticket, finding)
        except self._kernel.RootError as error:
            self._failed(error)
        return reference.decode("ascii")
