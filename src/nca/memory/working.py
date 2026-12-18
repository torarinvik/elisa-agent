"""Working memory: channels that hold the past by step, read back by experts, in RAM or on disk (§64).

A channel has a name the host gives it and an optional retention limit in steps. An entry is whatever
the host writes, held as it is. A channel with a finite limit holds, at step ``n``, the entry written at
``i`` with ``i <= n < i + capacity``. With no limit, entries remain addressable for the lifetime of the
memory. An entry may be pinned, which keeps it past its channel's limit (§64.4).

A memory given an ``IndexedStore`` or ``Store`` is also the long-term memory (§64.10). A channel given a ``Codec`` there is
**paged**: each entry is written through to the store when its step ends, and RAM holds the entries read or
written most lately, up to a budget of encoded bytes. An entry is read by the same address wherever it lies;
reading one that is not resident fetches it. Moving an entry out of RAM loses nothing and is a different act
from forgetting, which only a retention limit does. A memory opened on a store that an earlier one wrote goes
on from its step, with all it held. An entry may be written under a key and the newest entry of a key found
without knowing its step.

Beside the channels the memory has a scratchpad (§76.6): notes that whoever thinks leaves for the same step
and for later ones, each under a name and held until it is written again, dropped, or as old as the life it
was given.
"""
from __future__ import annotations

import time
from array import array
from collections import OrderedDict, deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass

from nca.memory.backend import MemoryBackend
from nca.memory.records import MemoryRecord
from nca.memory.replay import ResidencyReport
from nca.objects import Ref
from nca.memory.keeping import Access, Ahead, Guarded, Keeping, Use, _victims
from nca.memory.channels import IndexedChannels, Store
from nca.memory.indexed import ChannelState, IndexedStore
from nca.memory.store import Store as SQLiteStore
from nca.memory.journal import CachedPageReadResult, PageJournal


@dataclass(frozen=True)
class Entry:
    """What was written to a channel, and the step it was written at."""

    step: int
    item: object


@dataclass(frozen=True)
class Codec:
    """How the entries of a paged channel are written to bytes and read from them. The frame gives an entry
    no type and no encoding: both are the host's."""

    encode: Callable[[object], bytes]
    decode: Callable[[bytes], object]


@dataclass
class Paging:
    """What the paged channels hold in RAM, and what reading from the store has cost."""

    resident_bytes: int = 0
    resident_entries: int = 0
    disk_reads: int = 0
    misses: int = 0
    fetched_ahead: int = 0
    disk_seconds: float = 0.0


class Scratchpad:
    """Named notes over the working memory's count of steps (§76.6).

    A note is whatever its writer leaves, held as it is and never read here. Written under a name already
    there it takes the place of the note before it. Pass ``capacity=None`` to omit the note-count limit.
    """

    def __init__(self, capacity: int | None = 64) -> None:
        if capacity is not None and (type(capacity) is not int or capacity < 1):
            raise ValueError("a scratchpad's capacity must be a positive number of notes or None")
        self.capacity = capacity
        self.step = 0
        self._notes: dict[str, tuple[object, int]] = {}
        self._expires: dict[str, int] = {}

    def note(self, name: str, item: object, life: int | None = None) -> None:
        """Leave a note at this step. With a ``life`` it is held at this step and the ``life - 1`` after it;
        with none, until it is written again or dropped. ``MemoryError`` where the pad is full."""
        if life is not None and (type(life) is not int or life < 1):
            raise ValueError("a note's life must be a positive number of steps")
        if self.capacity is not None and name not in self._notes and len(self._notes) >= self.capacity:
            raise MemoryError(f"the scratchpad holds its {self.capacity} notes")
        self._notes[name] = (item, self.step)
        if life is None:
            self._expires.pop(name, None)
        else:
            self._expires[name] = self.step + life

    def __contains__(self, name: str) -> bool:
        return name in self._notes

    def read(self, name: str) -> object:
        """What is noted under a name; ``KeyError`` where nothing is."""
        return self._notes[name][0]

    def age(self, name: str) -> int:
        """How many steps ago the note under a name was written; ``KeyError`` where nothing is."""
        return self.step - self._notes[name][1]

    def drop(self, name: str) -> None:
        """Let go of the note under a name, if there is one."""
        self._notes.pop(name, None)
        self._expires.pop(name, None)

    def advance(self, step: int) -> None:
        """Go to a step, letting go of every note as old as its life."""
        self.step = step
        for name in [name for name, end in self._expires.items() if end <= step]:
            self.drop(name)


class WorkingMemory:
    """Named channels and a scratchpad over one step clock, each with a host-selected limit.

    A channel with capacity ``None`` keeps all its writes. A channel address is its name and write step. A
    scratchpad note can hold this address and read the entry later through ``at``.

    With a ``store``, the channels named in ``codecs`` are paged (§64.10), ``resident_bytes`` is the most their
    entries may take in RAM by encoded size. The independent ``resident_entries`` cap counts every
    cached page, including empty encodings. Each cap defaults to unlimited. The clock goes on from
    where the store's last writer left it. ``log`` is how many of the latest reads are kept in ``accesses``,
    each with ``reader`` as it stood, which a host sets to whoever it lets read, and of as many entries moved
    out their use is recalled. ``keeping`` says which resident entries to move out, the one read longest ago
    where there is none, and ``ahead`` which to fetch with one that was missed (§85); neither can change what
    is read. Each time entries are moved out, the share ``spare`` of the budget is freed beyond it, so that a
    rule that is dear to ask is asked less often.
    """

    def __init__(self, capacities: Mapping[str, int | None], notes: int | None = 64, *, store: Store | SQLiteStore | IndexedStore | None = None,
                 codecs: Mapping[str, Codec] | None = None, resident_bytes: int | None = None,
                 resident_entries: int | None = None, log: int = 0, keeping: Keeping | None = None, ahead: Ahead | None = None,
                 spare: float = 0.0) -> None:
        if any(capacity is not None and (type(capacity) is not int or capacity < 1)
               for capacity in capacities.values()):
            raise ValueError("a channel's capacity must be a positive number of steps or None")
        if resident_bytes is not None and (type(resident_bytes) is not int or resident_bytes < 0):
            raise ValueError("the resident budget must be a nonnegative number of bytes or None")
        if resident_entries is not None and (type(resident_entries) is not int or resident_entries < 0):
            raise ValueError("resident_entries must be a nonnegative integer or None")
        self.resident_entries = resident_entries
        if codecs and (store is None or not set(codecs) <= set(capacities)):
            raise ValueError("codecs are for channels of a memory that has a store")
        self.capacities = dict(capacities)
        self.store = store
        self._pages = IndexedChannels(store) if isinstance(store, IndexedStore) else store
        self.resident_bytes, self.paging = resident_bytes, Paging()
        self.step = 0 if self._pages is None else self._pages.clock()
        self.scratch = Scratchpad(notes)
        self.scratch.step = self.step
        self.reader: str | None = None
        if not 0.0 <= spare < 1.0:
            raise ValueError("the spare share of the budget must be at least nought and below one")
        self.keeping, self.ahead, self.spare = keeping, ahead, spare
        self._uses: dict[tuple[str, int], Use] = {}
        self._gone: OrderedDict[tuple[str, int], Use] = OrderedDict()
        self._read: dict[tuple[str, int], None] = {}
        self.accesses: deque[Access] = deque(maxlen=log)
        self._codecs = dict(codecs or {})
        self._held: dict[str, OrderedDict[int, Entry]] = {name: OrderedDict() for name in capacities}
        self._pinned: dict[str, dict[int, Entry]] = {name: {} for name in capacities}
        self._keys: dict[str, dict[bytes, OrderedDict[int, None]]] = {name: {} for name in capacities}
        self._key_at: dict[tuple[str, int], bytes] = {}
        self._resident: OrderedDict[tuple[str, int], bytes] = OrderedDict()
        self._unwritten: dict[tuple[str, int], tuple[bytes, bytes | None]] = {}

    def open(self, channel: str, capacity: int | None, codec: Codec | None = None) -> None:
        """Add a channel at this step, for whoever is to write it. It holds from now on what a channel of that
        capacity there from the first step would hold of what is written to it, and no other channel is
        touched (§64.1). With a codec it is paged."""
        if channel in self.capacities:
            raise ValueError(f"channel {channel!r} is already there")
        if capacity is not None and (type(capacity) is not int or capacity < 1):
            raise ValueError("a channel's capacity must be a positive number of steps or None")
        if codec is not None and self._pages is None:
            raise ValueError("a paged channel needs a memory that has a store")
        self.capacities[channel] = capacity
        self._held[channel], self._pinned[channel], self._keys[channel] = OrderedDict(), {}, {}
        if codec is not None:
            self._codecs[channel] = codec

    def advance(self) -> int:
        """Go to the next step, letting go of every entry no channel holds any longer (§64.1) and of every
        note as old as its life (§76.6), and writing what paged channels were written through to the store."""
        following = self.step + 1
        expire = {name: following - capacity + 1 for name, capacity in self.capacities.items()
                  if name in self._codecs and capacity is not None}
        self._persist(following, expire)
        return self._finish_advance(following)

    def _paged_channels(self) -> tuple[str, ...]:
        return tuple(name for name in self.capacities if name in self._codecs)

    def read_encoded_into(self, points: array[int] | memoryview, rows: array[int] | memoryview,
                          payload: bytearray | memoryview, *, resident_entries: int) -> CachedPageReadResult:
        """Read packed (paged channel index, step) pairs at the current clock.

        Channel indices follow registration order. Each visible page adds a
        signed 64-bit (request index, step, exclusive byte end) triple and
        its encoded bytes. Missing pages add no row. Pins extend retention.
        Current pending writes are visible without flushing.

        A private snapshot cache uses the remaining resident byte and entry
        budgets. The per-call entry limit may restrict it further.
        Its hits and pending reads count as hits in the receipt. Fetches
        count backing store lookups. Batch statistics are separate from interactive
        paging, access logs and learned policies. Keep the memory and disjoint
        buffers exclusive to this call. Failure leaves both outputs intact.
        """
        pages, names, channels, available, entries = self._read_context(payload, resident_entries)
        if isinstance(pages, IndexedChannels):
            return pages.store.read_working_into(
                pages.receipt, names, channels, points, rows, payload,
                resident_bytes=available, resident_entries=entries, _shared=isinstance(pages, Store))
        journal = PageJournal(pages)
        return journal._read_working_into(self.step, names, channels, points, rows, payload, available, entries)

    def read_and_replay_into(self, points: array[int] | memoryview, rows: array[int] | memoryview,
                             payload: bytearray | memoryview, budgets: Sequence[int], *,
                             resident_entries: int) -> tuple[CachedPageReadResult, ResidencyReport]:
        """Read indexed pages and compare cold byte budgets on the same snapshot.

        Follow read_encoded_into for buffer layout and ownership. Each simulation
        uses the remaining entry limit, counts pending pages as ordinary reads
        and ignores missing pages. The receipt describes the actual read.
        """
        pages, names, channels, available, entries = self._read_context(payload, resident_entries)
        if not isinstance(pages, IndexedChannels):
            raise ValueError("snapshot replay requires indexed working memory")
        return pages.store.read_and_replay_into(
            pages.receipt, names, channels, points, rows, payload, budgets,
            resident_bytes=available, resident_entries=entries, _shared=isinstance(pages, Store))

    def _read_context(
        self, payload: bytearray | memoryview, resident_entries: int,
    ) -> tuple[IndexedChannels | SQLiteStore, tuple[str, ...], list[ChannelState], int, int]:
        if self._pages is None or not self._codecs:
            raise ValueError("encoded reads require paged channels")
        if type(resident_entries) is not int or resident_entries < 0:
            raise ValueError("resident_entries must be a nonnegative integer")
        if self.resident_entries is not None:
            resident_entries = min(resident_entries, max(0, self.resident_entries - self.paging.resident_entries))
        available = memoryview(payload).nbytes
        if self.resident_bytes is not None:
            available = min(available, max(0, self.resident_bytes - self.paging.resident_bytes))
        names = self._paged_channels()
        channels: list[ChannelState] = []
        for name in names:
            page = self._unwritten.get((name, self.step))
            channels.append(dict(retention=self.capacities[name] or 0, pending=page is not None,
                                 encoded=page[0] if page is not None else b""))
        if isinstance(self._pages, Store):
            self._pages.check_clock(self.step)
        return self._pages, names, channels, available, resident_entries

    def advance_encoded(self, sizes: array[int] | memoryview, payload: bytes | memoryview) -> int:
        """Commit a sequence of already encoded steps in one native transaction.

        Supply signed 64-bit (value length, key length) pairs in step order,
        one per paged channel in channel registration order. Concatenate each
        value then its key in payload. Use -1 for a missing key and (-1, -1)
        for an absent page. Zero lengths mean present empty bytes.

        Flush pending writes first. Batch writes bypass the access log and
        resident cache. Reads load committed pages on demand. Use exclusive
        access to the memory and buffers for the duration of the call.
        """
        if self._pages is None or not self._codecs:
            raise ValueError("encoded steps require paged channels")
        if self._unwritten:
            raise ValueError("flush pending writes before advancing encoded steps")
        names = self._paged_channels()
        limits = array("q", (self.capacities[name] or 0 for name in names))
        if isinstance(self._pages, Store):
            following = self._pages.advance_encoded(names, limits, sizes, payload, expected_clock=self.step)
        elif isinstance(self._pages, IndexedChannels):
            following = self._pages.advance_encoded(names, limits, sizes, payload)
        else:
            journal = PageJournal(self._pages)
            following = journal.advance_encoded(self.step, names, limits, sizes, payload)
        if following == self.step:
            return self.step
        return self._finish_advance(following)

    def _finish_advance(self, following: int) -> int:
        previous, self.step = self.step, following
        self.scratch.advance(following)
        # The store already expired paged history. A guard still has its
        # own shadow pages and clock, even when the live cache is empty.
        if (len(self._codecs) == len(self._held) and not self._resident and not self._read
                and not isinstance(self.keeping, Guarded)):
            return following
        if following > previous + 1:
            keys = list(self._resident)
            if isinstance(self.keeping, Guarded):
                keys.extend(self.keeping._resident_keys())
            for channel, address in keys:
                capacity = self.capacities[channel]
                if capacity is not None and previous - capacity < address <= following - capacity:
                    self._expire(channel, address)
        for name, held in self._held.items():
            capacity = self.capacities[name]
            if capacity is None:
                continue
            if name in self._codecs:
                if following == previous + 1:
                    self._expire(name, following - capacity)
                continue
            while held and next(iter(held)) + capacity <= following:
                address, _ = held.popitem(last=False)
                if address not in self._pinned[name]:
                    self._unindex(name, address)
        reads = tuple(self._read)
        self._read.clear()
        if isinstance(self.keeping, Guarded):
            self.keeping._advance(previous, reads, following - previous)
        elif self.keeping is not None and reads:
            self.keeping.seen(previous, reads)
        if self.ahead is not None and reads:
            self.ahead.seen(previous, reads)
        self._trim()
        return following

    def _persist(self, clock: int, expire: Mapping[str, int]) -> None:
        if self._pages is not None:
            rows = [(channel, step, encoded, key) for (channel, step), (encoded, key) in self._unwritten.items()]
            if isinstance(self._pages, Store):
                self._pages.write(rows, clock, expire=expire, expected_clock=self.step)
            else:
                self._pages.write(rows, clock, expire=expire)
            self._unwritten.clear()

    def flush(self) -> None:
        """Persist pending pages without advancing time. Failed writes remain pending."""
        self._persist(self.step, {})
        self._trim()

    def _trim(self) -> None:
        if isinstance(self.keeping, Guarded):
            self.keeping._trim(self.step, self.resident_bytes, self.resident_entries, self.spare,
                               self.accesses.maxlen or 0)
        for key in _victims(self.step, self.keeping, self._resident, self._uses, self.paging.resident_bytes,
                            self.paging.resident_entries, self.resident_bytes, self.resident_entries,
                            self.spare, lambda key: len(self._resident[key])):
            self._leave(*key)

    def write(self, channel: str, item: object, key: bytes | None = None) -> Entry:
        """Write the entry of this step to a channel; a channel has one entry a step. Under a ``key``, the entry
        can be found by it (``newest``)."""
        entry, held = Entry(self.step, item), self._held[channel]
        if self.step in held or (channel, self.step) in self._unwritten:
            raise ValueError("this channel already has an entry at this step")
        if channel in self._codecs:
            assert self._pages is not None
            if self._pages.read(channel, self.step):
                raise ValueError("this channel already has an entry at this step")
            encoded = bytes(self._codecs[channel].encode(item))
            self._unwritten[channel, self.step] = encoded, key
            self._settle(channel, self.step, encoded)
            if isinstance(self.keeping, Guarded):
                self.keeping._touch((channel, self.step), len(encoded))
            self._trim()
            if self.accesses.maxlen:
                self.accesses.append(Access(self.step, channel, self.step, self.reader, True, True))
        else:
            held[self.step] = entry
            if key is not None:
                self._keys[channel].setdefault(key, OrderedDict())[self.step] = None
                self._key_at[channel, self.step] = key
        return entry

    def _unindex(self, channel: str, step: int) -> None:
        key = self._key_at.pop((channel, step), None)
        if key is not None:
            addresses = self._keys[channel][key]
            del addresses[step]
            if not addresses:
                del self._keys[channel][key]

    def _expire(self, channel: str, step: int) -> None:
        self._leave(channel, step)
        if isinstance(self.keeping, Guarded):
            self.keeping._expire((channel, step), self.accesses.maxlen or 0)

    def _leave(self, channel: str, step: int) -> None:
        """Take an entry out of RAM, if it is there."""
        found = self._resident.pop((channel, step), None)
        if found is not None:
            self.paging.resident_bytes -= len(found)
            self.paging.resident_entries -= 1
            use = self._uses.pop((channel, step))
            if self.accesses.maxlen:
                self._gone[channel, step] = use
                if len(self._gone) > self.accesses.maxlen:
                    self._gone.popitem(last=False)

    def _settle(self, channel: str, step: int, encoded: bytes) -> None:
        self._resident[channel, step] = encoded
        self._uses[channel, step] = self._gone.pop((channel, step), Use(step))
        self.paging.resident_bytes += len(encoded)
        self.paging.resident_entries += 1

    def newest(self, channel: str, key: bytes) -> int | None:
        """The newest retained address under a key, including pins and pending writes."""
        if channel not in self._codecs:
            addresses = self._keys[channel].get(key)
            return next(reversed(addresses)) if addresses else None
        pending = self._unwritten.get((channel, self.step))
        if pending is not None and pending[1] == key:
            return self.step
        assert self._pages is not None
        return self._pages.newest(channel, key)

    def serves(self, channel: str, age: int) -> bool:
        """Whether the retention policy serves this nonnegative age (§64.1, §64.9)."""
        capacity = self.capacities[channel]
        return age >= 0 and (capacity is None or age < capacity)

    def together(self, channels: tuple[str, ...]) -> int | None:
        """The shortest finite retention limit among these channels, or ``None`` if all retain their history."""
        if not channels:
            raise ValueError("at least one channel is required")
        limits = (self.capacities[channel] for channel in channels)
        return min((limit for limit in limits if limit is not None), default=None)

    def _entry(self, channel: str, step: int) -> Entry | None:
        """An available entry, fetched if it is paged and not resident."""
        if channel not in self._codecs:
            return self._held[channel].get(step) or self._pinned[channel].get(step)
        assert self._pages is not None
        if not self.serves(channel, self.step - step) and not self._pages.pinned(channel, step):
            return None
        resident = (channel, step) in self._resident
        if not resident:
            pending = self._unwritten.get((channel, step))
            if pending is not None:
                self._settle(channel, step, pending[0])
                resident = True
            else:
                self.paging.misses += 1
                more = [] if self.ahead is None else [
                    other for other in dict.fromkeys(self.ahead.after(channel, step))
                    if other != step and (channel, other) not in self._resident and self.serves(channel, self.step - other)]
                began = time.perf_counter()
                rows = self._pages.read_some(channel, [step, *more]) if more else self._pages.read(channel, step)
                self._take(channel, rows, began)
                if more and isinstance(self.keeping, Guarded):
                    for other, encoded in rows:
                        if other != step:
                            self.keeping._touch((channel, other), len(encoded))
                self.paging.fetched_ahead += sum(address != step for address, _ in rows)
        try:
            return self._read_page(channel, step, resident)
        finally:
            self._trim()

    def _read_page(self, channel: str, step: int, resident: bool) -> Entry | None:
        address = (channel, step)
        encoded = self._resident.get(address)
        if encoded is None:
            return None
        if isinstance(self.keeping, Guarded):
            self.keeping._touch(address, len(encoded), read=self.step, pending=address in self._unwritten)
        self._resident.move_to_end(address)
        self._uses[address] = self._uses[address].read(self.step)
        if self.keeping is not None or self.ahead is not None:
            self._read[address] = None
        if self.accesses.maxlen:
            self.accesses.append(Access(self.step, channel, step, self.reader, resident))
        return Entry(step, self._codecs[channel].decode(encoded))

    def _take(self, channel: str, rows: list[tuple[int, bytes]], began: float) -> None:
        """Cache immutable encodings so payload mutations cannot change a later read."""
        self.paging.disk_reads += 1
        self.paging.disk_seconds += time.perf_counter() - began
        for step, encoded in rows:
            if (channel, step) not in self._resident:
                self._settle(channel, step, encoded)

    def at(self, channel: str, step: int) -> object:
        """What a channel was written at a step, where that is held or pinned; ``KeyError`` where it is gone
        or was never written."""
        entry = self._entry(channel, step)
        if entry is None:
            raise KeyError(f"channel {channel!r} has nothing available from step {step}")
        return entry.item

    def back(self, channel: str, age: int) -> object:
        """What a channel was written ``age`` steps ago; ``LookupError`` where the capacity does not serve that."""
        if not self.serves(channel, age):
            raise LookupError(f"channel {channel!r} does not serve an age of {age}")
        return self.at(channel, self.step - age)

    def recent(self, channel: str, steps: int) -> tuple[Entry, ...]:
        """The entries a channel was written in the last ``steps`` steps, oldest first.

        A failed store read leaves resident pages and pending writes intact.
        """
        if not self.serves(channel, steps - 1):
            raise LookupError(f"channel {channel!r} does not serve {steps} steps")
        cutoff = self.step - steps + 1
        if channel in self._codecs:
            assert self._pages is not None
            first = max(cutoff, 0)
            try:
                width = self.step - first + 1
                if width < len(self._resident):
                    hits = {step for step in range(first, self.step + 1) if (channel, step) in self._resident}
                else:
                    hits = {step for name, step in self._resident if name == channel and first <= step <= self.step}
                pending = self._unwritten.get((channel, self.step)) if self.step not in hits else None
                if pending is not None:
                    hits.add(self.step)
                fetch = len(hits) < width
                began = time.perf_counter() if fetch else 0.0
                rows = self._pages.read(channel, first, self.step) if fetch else []
                if pending is not None:
                    self._settle(channel, self.step, pending[0])
                available = hits
                if fetch:
                    self._take(channel, rows, began)
                    self.paging.misses += sum(step not in hits for step, _ in rows)
                    available = hits.union(step for step, _ in rows)
                addresses = range(first, self.step + 1) if len(available) == width else sorted(available)
                return tuple(entry for step in addresses
                             if (entry := self._read_page(channel, step, step in hits)) is not None)
            finally:
                self._trim()
        entries = []
        for step, entry in reversed(self._held[channel].items()):
            if step < cutoff:
                break
            entries.append(entry)
        return tuple(reversed(entries))

    def pin(self, channel: str, step: int) -> None:
        """Keep an available entry until it is released (§64.4); ``KeyError`` where it is gone."""
        entry = self._entry(channel, step)
        if entry is None:
            raise KeyError(f"channel {channel!r} has nothing available from step {step}")
        if channel in self._codecs:
            assert self._pages is not None
            self.flush()
            self._pages.pin(channel, step, True)
        else:
            self._pinned[channel][step] = entry

    def release(self, channel: str, step: int) -> None:
        """Stop keeping a pinned entry; it stays while its channel still holds it."""
        if channel in self._codecs:
            assert self._pages is not None
            capacity = self.capacities[channel]
            before = self.step - capacity + 1 if capacity is not None else None
            self._pages.pin(channel, step, False, before=before)
            if not self.serves(channel, self.step - step):
                self._expire(channel, step)
        elif self._pinned[channel].pop(step, None) is not None and step not in self._held[channel]:
            self._unindex(channel, step)

    def keep(self, channel: str, step: int, backend: MemoryBackend, record: Callable[[Entry], MemoryRecord]) -> Ref:
        """Append a host-encoded snapshot of an available entry as an independent record (§64.4)."""
        return backend.append(record(Entry(step, self.at(channel, step))))
