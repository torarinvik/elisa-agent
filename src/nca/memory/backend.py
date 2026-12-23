"""Structural interface for host-provisioned episodic storage backends."""
from __future__ import annotations

from array import array
from collections.abc import Sequence
from typing import Protocol

from nca.memory.records import MemoryRecord
from nca.objects import Ref


class MemoryBackend(Protocol):
    """Episodic storage contract, independent of database implementation.

    Implementations must mediate reads and writes through the configured effects,
    verify record identities, enforce provenance and persistent byte admission,
    and serialize append transactions. Duplicate appends are idempotent. Missing
    references raise KeyError; invalid records or inconsistent identities fail.
    These semantic obligations require backend validation: structural typing alone
    does not establish them. The host trusts and provisions the backend.
    """

    @property
    def read_effect(self) -> str:
        """Host-selected authority required for get, scan and usage."""
        ...

    @property
    def write_effect(self) -> str:
        """Host-selected authority required for append."""
        ...

    def get(self, reference: Ref) -> MemoryRecord:
        """Return the exact immutable record bound to a verified reference."""
        ...

    def append(self, record: MemoryRecord) -> Ref:
        """Atomically admit a record and its logical byte charge, or change nothing."""
        ...

    def append_position(self, record: MemoryRecord) -> tuple[int, Ref]:
        """Atomically append and return its non-reused position and reference.

        Duplicate records return their original position; fresh ticket users
        supply fresh nonces. Positions survive deletion and reopening.
        """
        ...

    def remove(self, reference: Ref) -> int:
        """Atomically delete a record that no record names as a parent, freeing
        and returning its logical byte charge."""
        ...

    def evict_into(self, references: Sequence[Ref], guarded: bytes, needed: int, freed: array[int]) -> int:
        """Remove distinct records in order until ``needed`` bytes are free, all of them if it is negative.

        A record whose flag in ``guarded`` is set stays, and so does one that is a parent. ``freed`` holds a zero for
        each record and takes the bytes that its removal frees, also of the removals before a failure, which last.
        Return how many records were come to; a missing one raises KeyError.
        """
        ...

    def usage(self) -> tuple[int, int]:
        """Return logical encoded bytes and record count in one snapshot."""
        ...

    def scan(self, *, after: int = 0, limit: int) -> tuple[tuple[int, Ref], ...]:
        """Bounded append-order enumeration with strictly increasing positions.

        Positions start above zero. Later commits receive higher positions;
        deleting records never permits their positions to be reused, including
        after reopening an empty store. Duplicate appends do not move a cursor.
        after and limit are nonnegative integers.
        """
        ...

    def close(self) -> None:
        """Host lifecycle operation, after outstanding calls finish."""
        ...
