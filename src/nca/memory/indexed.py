"""Host access to the standalone runner's immutable native page snapshots."""

from __future__ import annotations

import os
from array import array
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import TYPE_CHECKING, NotRequired, TypedDict

from nca import native
from nca.memory.records import MemoryFull
from nca.memory.replay import ResidencyReport, _Policy


if TYPE_CHECKING:
    from nca.memory.indexed_records import IndexedRecords


class ChannelState(TypedDict):
    retention: int
    pending: bool
    encoded: bytes


class PageChange(TypedDict):
    """Replace a page and optionally remove earlier addresses in its channel."""

    channel: int
    address: int
    bytes: bytes
    expire_before: NotRequired[bool]


class PageLookup(TypedDict):
    channel: int
    address: int


class PageReceipt(TypedDict):
    """Identity, generation, latest transaction, logical clock and live page count."""

    store: int
    generation: int
    transaction: int
    clock: int
    entries: int


class ChannelWrite(TypedDict):
    """One new address. Set keyed even for an explicitly empty lookup key."""

    address: int
    bytes: bytes
    keyed: NotRequired[bool]
    key: bytes


class ChannelBatch(TypedDict):
    """One channel's contribution to a frame. Names are UTF-8 bytes."""

    name: bytes
    writes: Sequence[ChannelWrite]
    before: NotRequired[int]
    change_pin: NotRequired[bool]
    address: NotRequired[int]
    pinned: NotRequired[bool]


class ChannelStep(TypedDict):
    """One logical clock step inside a native channel transaction."""

    clock: int
    batches: Sequence[ChannelBatch]


class ChannelRow(TypedDict):
    address: int
    pinned: bool
    bytes: bytes


class ChannelRead(TypedDict):
    receipt: PageReceipt
    capacity: int
    used: int
    rows: list[ChannelRow]


class PageReadResult(TypedDict):
    """Clock of the read snapshot and the written row and byte counts."""

    clock: int
    rows: int
    bytes: int


class CachedPageReadResult(PageReadResult):
    """Snapshot receipt with resident hits and backing store lookups."""

    hits: int
    fetches: int


class StoreConflict(RuntimeError):
    """The snapshot changed or the proposed transition conflicts with the store."""


class UncertainCommit(RuntimeError):
    """Inspect the durable transaction identity before attempting another update."""


class IndexedStore:
    """Host-only native page file. Do not give raw file authority to experts.

    Each operation opens the file independently. Keep the path stable and
    borrowed buffers unchanged until the call returns. The directory budget
    limits both stored and expanded metadata. Inspection and point reads
    scan every record but only retain matching entries. Callers separately
    budget requests, output buffers and staging space for payloads.
    """

    def __init__(self, path: str | Path, *, directory_bytes: int = 64 << 20) -> None:
        self._path = os.fsencode(Path(path).absolute())
        if b"\0" in self._path:
            raise ValueError("store paths cannot contain NUL")
        if type(directory_bytes) is not int or directory_bytes < 16:
            raise ValueError("directory_bytes must allow at least the 16-byte header")
        self._budget = directory_bytes
        kernel = native.load("indexed_pages")
        if kernel is None:
            raise ImportError("indexed storage requires the native indexed_pages extension")
        self._kernel = kernel

    def records(self, *, read_effect: str, write_effect: str, channel: str = "records",
                payload_bytes: int = 64 << 20) -> IndexedRecords:
        """Claim or reopen a record channel sharing capacity with named pages."""
        from nca.memory.indexed_records import IndexedRecords

        return IndexedRecords(self, channel, read_effect, write_effect, payload_bytes)

    def create(self, identity: int, transaction: int, changes: Sequence[PageChange], *,
               clock: int = 0) -> PageReceipt:
        """Create exclusively. Supply nonzero IDs and strictly sorted (channel, address) pairs."""
        try:
            result: PageReceipt = self._kernel.create(
                self._path, identity, transaction, clock, changes, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def create_encoded(self, identity: int, transaction: int, rows: array[int] | memoryview,
                       payload: bytes | memoryview, *, clock: int = 0) -> PageReceipt:
        """Create exclusively using the packed row and payload format of update_encoded."""
        try:
            result: PageReceipt = self._kernel.create_encoded(
                self._path, identity, transaction, clock, rows, payload, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def inspect(self) -> PageReceipt:
        """Read the most recent committed directory without loading page bodies."""
        try:
            result: PageReceipt = self._kernel.inspect(self._path, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def create_channels(self, identity: int, transaction: int, *, capacity_bytes: int) -> PageReceipt:
        """Create an empty named store exclusively, with one shared logical byte limit."""
        if type(capacity_bytes) is not int or not 0 <= capacity_bytes < 1 << 63:
            raise ValueError("capacity_bytes must be a nonnegative signed 64-bit size")
        try:
            result: PageReceipt = self._kernel.create_channels(
                self._path, identity, transaction, capacity_bytes, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    @staticmethod
    def _check_staging(staging_bytes: int) -> None:
        if type(staging_bytes) is not int or not 0 <= staging_bytes < 1 << 63:
            raise ValueError("staging_bytes must be a nonnegative signed 64-bit size")

    def write_frames(self, previous: PageReceipt, transaction: int, steps: Sequence[ChannelStep], *,
                     staging_bytes: int = 64 << 20) -> PageReceipt:
        """Commit ordered steps together. Each step sees all prior staged changes.

        The byte limit covers the aggregate encoded step payloads including
        headers and keys. Directory workspace and the final live copy are separate.
        """
        self._check_staging(staging_bytes)
        try:
            result: PageReceipt = self._kernel.write_frames(
                self._path, previous, transaction, steps, self._budget, staging_bytes)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def write_frames_encoded(self, previous: PageReceipt, transaction: int, names: Sequence[str],
                             frames: array[int] | memoryview, groups: array[int] | memoryview,
                             pages: array[int] | memoryview, payload: bytes | memoryview, *,
                             staging_bytes: int = 64 << 20) -> PageReceipt:
        """Commit packed journal frames with strictly increasing addresses per group.

        Signed 64-bit rows contain (clock, group end), (name index, expiry flag,
        cutoff, page end) and (address, value end, key end). Ends are exclusive.
        Use -1 for an absent key. Keep input buffers stable until return.
        """
        self._check_staging(staging_bytes)
        try:
            result: PageReceipt = self._kernel.write_frames_encoded(
                self._path, previous, transaction, names, frames, groups, pages, payload,
                self._budget, staging_bytes)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def advance_encoded(self, previous: PageReceipt, transaction: int, names: Sequence[str],
                        limits: array[int] | memoryview,
                        sizes: array[int] | memoryview, payload: bytes | memoryview, *,
                        staging_bytes: int = 64 << 20, _shared: bool = False) -> PageReceipt:
        """Advance one clock tick per row of channel length pairs atomically.

        Each signed 64-bit pair gives value and key lengths in payload order.
        Use (-1, -1) for absence and -1 for a missing key. A positive limit
        retains addresses from the new clock minus the limit plus one.
        Zero disables expiry. Keep buffers stable until return.
        """
        self._check_staging(staging_bytes)
        try:
            result: PageReceipt = self._kernel.advance_encoded(
                self._path, previous, transaction, names, limits, sizes, payload,
                self._budget, staging_bytes, _shared)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def write_frame(self, previous: PageReceipt, transaction: int, clock: int,
                    batches: Sequence[ChannelBatch]) -> PageReceipt:
        """Commit distinct channels together after applying all expirations.

        Each channel may insert sorted addresses or change one pin. A frame
        can advance the clock without any batches.
        """
        try:
            result: PageReceipt = self._kernel.write_frame(
                self._path, previous, transaction, clock, batches, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def write_channel(self, previous: PageReceipt, transaction: int, clock: int, name: str,
                      writes: Sequence[ChannelWrite], *, before: int = 0) -> PageReceipt:
        """Expire unpinned pages below before, insert sorted new addresses and advance the clock.

        Incoming pages below the cutoff are skipped. A failed insertion rolls back expiry.
        """
        return self._change_channel(previous, transaction, clock, name, writes, before, None, False)

    def pin_channel(self, previous: PageReceipt, transaction: int, name: str, address: int,
                    pinned: bool, *, before: int = 0) -> PageReceipt:
        """Change a page pin before applying expiry in the same generation."""
        if type(address) is not int or not 0 <= address < 1 << 63 or type(pinned) is not bool:
            raise ValueError("pinning requires a nonnegative signed 64-bit address and a boolean")
        return self._change_channel(previous, transaction, previous["clock"], name, (), before, address, pinned)

    def forget_channel(self, previous: PageReceipt, transaction: int, name: str, before: int) -> PageReceipt:
        """Release unpinned pages strictly below the cutoff without advancing the clock."""
        return self.write_channel(previous, transaction, previous["clock"], name, (), before=before)

    def _change_channel(self, previous: PageReceipt, transaction: int, clock: int, name: str,
                        writes: Sequence[ChannelWrite], before: int, address: int | None,
                        pinned: bool) -> PageReceipt:
        if type(before) is not int or not -(1 << 63) <= before < 1 << 63:
            raise ValueError("cutoff must be a signed 64-bit address")
        policy = dict(before=before, change_pin=address is not None, address=address or 0, pinned=pinned)
        try:
            result: PageReceipt = self._kernel.write_channel(
                self._path, previous, transaction, clock, name.encode(), writes, self._budget, policy)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def read_channel(self, name: str, first: int = 0, last: int = (1 << 63) - 1, *,
                     key: bytes | None = None, payload: bool = True,
                     payload_bytes: int = 64 << 20) -> ChannelRead:
        """Read an inclusive range of named working pages from one snapshot.

        Supplying a key selects only the newest match in the range, including
        for an empty key. With payload=False rows carry just address and pin
        information and an empty bytes field. Record channels are excluded.
        """
        if any(type(n) is not int or not 0 <= n < 1 << 63 for n in (first, last, payload_bytes)):
            raise ValueError("addresses and payload budget must be nonnegative signed 64-bit sizes")
        if key is not None and not isinstance(key, bytes):
            raise TypeError("key must be bytes or None")
        query = dict(name=name.encode(), first=first, last=last, keyed=key is not None,
                     key=key or b"", payload=payload)
        try:
            result: ChannelRead = self._kernel.read_channel(self._path, query, self._budget, payload_bytes)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def compact_to(self, destination: str | Path, expected: PageReceipt, *,
                   output_bytes: int = (1 << 63) - 1) -> PageReceipt:
        """Copy the current live pages into a new file in a trusted directory.

        The destination retains the source identity and generation. Keep one
        authoritative writer and coordinate cutover after readers have drained.
        Publication never replaces a file. If directory synchronization or
        cleanup fails after publication, inspect the destination before retrying.
        The output limit includes root slots, payloads and directory bytes.
        """
        target = os.fsencode(Path(destination).absolute())
        if b"\0" in target:
            raise ValueError("destination paths cannot contain NUL")
        if type(output_bytes) is not int or not 0 <= output_bytes < 1 << 63:
            raise ValueError("output_bytes must be a nonnegative signed 64-bit size")
        try:
            result: PageReceipt = self._kernel.compact_to(
                self._path, target, expected, self._budget, output_bytes)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def update(self, previous: PageReceipt, transaction: int, changes: Sequence[PageChange], *,
               clock: int | None = None) -> PageReceipt:
        """Atomically apply sorted changes to the supplied store generation.

        After an uncertain outcome, repeat the exact call with the original
        receipt. While that transaction is still current, a matching retry
        returns its receipt without appending a new generation. A conflict
        after later writes cannot establish whether the first call succeeded.
        """
        try:
            result: PageReceipt = self._kernel.update(
                self._path, previous["store"], previous["generation"], transaction,
                previous["clock"] if clock is None else clock, changes, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def bind_update(self, changes: Sequence[PageChange]) -> Callable[[PageReceipt, int, int], PageReceipt]:
        """Freeze sorted page changes for repeated commits on this store.

        Call the result with (previous, transaction, clock). Each call uses
        the live store and the supplied generation, including on exact retry.
        Rebind to pick up changes to the source dictionaries.
        """
        try:
            frame = self._kernel.bind_pages(changes, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        rows = array("Q", frame["rows"])
        payload: bytes = frame["data"]

        def commit(previous: PageReceipt, transaction: int, clock: int) -> PageReceipt:
            return self.update_encoded(previous, transaction, rows, payload, clock=clock)

        return commit

    def update_encoded(self, previous: PageReceipt, transaction: int, rows: array[int] | memoryview,
                       payload: bytes | memoryview, *, clock: int | None = None) -> PageReceipt:
        """Commit packed unsigned 64-bit rows and their contiguous payload.

        Each row contains channel, address, cumulative byte end and a 0/1
        expire-before flag. Only the first row per channel may request expiry.
        Equal successive ends encode empty pages. The last end must consume
        the whole payload. Keep both buffers stable until the call returns.
        Exact retries follow the same rules as ``update``.
        """
        try:
            result: PageReceipt = self._kernel.update_encoded(
                self._path, previous["store"], previous["generation"], transaction,
                previous["clock"] if clock is None else clock, rows, payload, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def read_working_into(self, expected: PageReceipt, names: Sequence[str], channels: Sequence[ChannelState],
                          points: array[int] | memoryview, rows: array[int] | memoryview,
                          payload: bytearray | memoryview, *, resident_bytes: int,
                          resident_entries: int, _shared: bool = False) -> CachedPageReadResult:
        """Read signed (channel index, address) pairs against a single receipt.

        Supply disjoint outputs for (request index, address, byte end) triples
        and concatenated values. Keep input buffers stable until return.
        Pending values override the current address. Pins bypass retention.
        """
        try:
            result: CachedPageReadResult = self._kernel.read_working_into(
                self._path, expected, channels, names, points, rows, payload,
                {"bytes": resident_bytes, "entries": resident_entries}, self._budget, _shared)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def read_and_replay_into(self, expected: PageReceipt, names: Sequence[str], channels: Sequence[ChannelState],
                             points: array[int] | memoryview, rows: array[int] | memoryview,
                             payload: bytearray | memoryview, budgets: Sequence[int], *, resident_bytes: int,
                             resident_entries: int, _shared: bool = False) -> tuple[CachedPageReadResult, ResidencyReport]:
        """Read one indexed snapshot and replay its visible pages before publishing outputs.

        Use disjoint buffers as for read_working_into. Each simulated byte budget
        starts cold with the same entry limit. Pending values count as ordinary
        pages in the simulation. The receipt reports actual reader hits.
        """
        policy = _Policy(len(points) // 2, budgets, resident_entries)
        misses = array("q", [0]) * len(policy.budgets)
        try:
            result: CachedPageReadResult = self._kernel.read_and_replay_into(
                self._path, expected, channels, names, points, rows, payload,
                {"bytes": resident_bytes, "entries": resident_entries}, self._budget, policy.budgets, misses, _shared)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result, ResidencyReport(result["rows"], tuple(misses))

    def read_into(self, points: Sequence[PageLookup], ends: array[int] | memoryview,
                  output: bytearray | memoryview) -> PageReceipt:
        """Pack one snapshot's values in request order. Use disjoint writable buffers.

        Each signed 64-bit end is cumulative. Missing pages give -1 without
        advancing the cursor. An empty page repeats the current cursor.
        """
        try:
            result: PageReceipt = self._kernel.read_into(self._path, points, ends, output, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    def read_encoded_into(self, pairs: array[int] | memoryview, ends: array[int] | memoryview,
                          output: bytearray | memoryview) -> PageReceipt:
        """Read packed unsigned 64-bit channel/address pairs with read_into output semantics."""
        try:
            result: PageReceipt = self._kernel.read_encoded_into(self._path, pairs, ends, output, self._budget)
        except self._kernel.RootError as error:
            self._raise(error.variant)
            raise
        return result

    @staticmethod
    def _raise(variant: str) -> None:
        if variant == "Corrupt":
            raise ValueError("damaged native store or page")
        if variant == "Unsupported":
            raise ValueError("unsupported native store format")
        if variant == "Conflict":
            raise StoreConflict("conflicting snapshot, clock, transaction or page order")
        if variant == "Storage":
            raise OSError("native store I/O failed")
        if variant == "Uncertain":
            raise UncertainCommit("publication outcome uncertain, inspect the store before retrying")
        if variant == "Exhausted":
            raise BufferError("native storage budget, output buffer or address space exhausted")
        if variant == "Capacity":
            raise MemoryFull("the store's logical-byte capacity is exhausted")
        if variant == "RetainedParent":
            raise ValueError("memory record is a parent of a retained record")
        if variant == "MissingParent":
            raise ValueError("memory parent does not exist")
        if variant == "DigestMismatch":
            raise ValueError("memory record digest mismatch or identity collision")
        if variant == "SupersessionType":
            raise ValueError("superseded record has a different type")
        if variant == "Refused":
            raise ValueError("invalid page channel or duplicate address")
        if variant == "EarlierFormat":
            raise ValueError("this is a memory store of the earlier format, an SQLite file: bring it into a new file with "
                             "nca.memory.legacy.import_sqlite, which leaves the old one as it is")
        if variant == "NeedsCursor":
            raise ValueError("this store of version 1 does not say how many positions it has given out: legacy_cursor "
                             "has to be the highest of them, removed records included")
        if variant == "Unreadable":
            raise ValueError("a record of the history is not written as its writers write")
