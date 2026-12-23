"""Immutable typed episodic records and canonical transport encoding."""
from __future__ import annotations

import hashlib
import json
import math
from dataclasses import dataclass, fields

from nca.abi import TypeId, canonical_type
from nca.native import required
from nca.objects import Ref


class MemoryFull(RuntimeError):
    """Appending would exceed the persistent logical-byte capacity."""


class _RecordState:
    """Keep vars(record) available without retaining a dictionary per record."""

    __slots__ = ()

    @property
    def __dict__(self) -> dict[str, object]:
        return {field.name: getattr(self, field.name) for field in fields(MemoryRecord)}


@dataclass(frozen=True, slots=True, weakref_slot=True)
class MemoryRecord(_RecordState):
    type_id: TypeId
    payload: bytes
    producer: str
    observed_at: float
    parents: tuple[Ref, ...] = ()
    confidence: float | None = None
    supersedes: Ref | None = None

    def __post_init__(self) -> None:
        if canonical_type(self.type_id) != self.type_id:
            raise ValueError("memory type identifier must be canonical")
        if type(self.payload) is not bytes:
            raise TypeError("memory payload must be immutable bytes")
        if not isinstance(self.producer, str) or not self.producer:
            raise ValueError("memory producer identity must be nonempty")
        if not math.isfinite(self.observed_at):
            raise ValueError("observation time must be finite")
        if self.confidence is not None and not (
            math.isfinite(self.confidence) and 0 <= self.confidence <= 1
        ):
            raise ValueError("confidence must be absent or finite in [0, 1]")
        if type(self.parents) is not tuple:
            object.__setattr__(self, "parents", tuple(self.parents))
        for parent in self.parents:
            if not isinstance(parent, str):
                raise TypeError("parent references must be strings")
        if self.supersedes is not None and self.supersedes not in self.parents:
            raise ValueError("superseded record must be a parent")

    # Older records were pickled with a dictionary of named fields.
    def __getstate__(self) -> dict[str, object]:
        state = {field.name: getattr(self, field.name) for field in fields(self)}
        if type(self) is not MemoryRecord:
            # A subclass can have a separate instance dictionary.
            return {**vars(self), **state}
        return state

    def __setstate__(self, state: dict[str, object]) -> None:
        if hasattr(self, "type_id"):
            raise AttributeError("cannot restore an initialized memory record")
        names = {field.name for field in fields(self)}
        for name in names:
            object.__setattr__(self, name, state[name])
        if type(self) is not MemoryRecord:
            vars(self).update((name, value) for name, value in state.items() if name not in names)
        self.__post_init__()

    def encode(self) -> bytes:
        """Canonical transport encoding; no interpretation of payload contents."""
        kernel = required("indexed_pages")
        try:
            held: list[object] = []
            return bytes(kernel.bind_records(kernel.read_memories((self,), held), (1 << 63) - 1)["payload"])
        except kernel.RootError as error:
            raise ValueError("the parents of a memory record must be references of records") from error

    @property
    def ref(self) -> Ref:
        return _digest(self.encode())


def _digest(encoded: bytes) -> Ref:
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def _decode(encoded: bytes) -> MemoryRecord:
    data = json.loads(encoded)
    record = MemoryRecord(data["type"], bytes.fromhex(data["payload"]), data["producer"],
                          data["observed_at"], tuple(data["parents"]), data["confidence"],
                          data["supersedes"])
    if record.encode() != encoded:
        raise ValueError("memory record encoding is not canonical")
    return record
