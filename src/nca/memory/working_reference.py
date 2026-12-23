"""Working memory in Python (§64): the reference that the kernel is compared with, and the one for hosts without a
kernel and for the older SQLite stores. ``WorkingMemory`` and ``Scratchpad`` make these where they are needed."""
from __future__ import annotations

import time
from array import array
from collections import Counter, OrderedDict, deque
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence

from nca.memory.channels import IndexedChannels, Store
from nca.memory.indexed import CachedPageReadResult, ChannelState, IndexedStore
from nca.memory.journal import PageJournal
from nca.memory.keeping import Access, Ahead, Groups, Guarded, Item, Keeping, Key, Use
from nca.memory.replay import ResidencyReport
from nca.memory.store import Store as SQLiteStore
from nca.memory.working import Codec, Entry, Paging, Scratchpad, WorkingMemory


def _victims(step: int, rule: Keeping | None, held: Iterable[Key], uses: dict[Key, Use],
             size: int, count: int, budget: int | None, entries: int | None, spare: float,
             page_size: Callable[[Key], int]) -> Iterator[Key]:
    """Score once on overflow, then remove in stable order until both limits fit."""
    if (budget is None or size <= budget) and (entries is None or count <= entries):
        return
    keys = list(held)
    if rule is not None:
        scores = rule.foretell(step, keys, [uses[key] for key in keys])
        keys = [keys[index] for index in sorted(range(len(keys)), key=lambda i: -scores[i])]
    if spare:
        budget = int(budget * (1 - spare)) if budget is not None else None
        entries = int(entries * (1 - spare)) if entries is not None else None
    for key in keys:
        if (budget is None or size <= budget) and (entries is None or count <= entries):
            break
        size -= page_size(key)
        count -= 1
        yield key


class _Shadow:
    """An interactive cache of sizes and histories, with no payloads."""

    def __init__(self) -> None:
        self.held: OrderedDict[Key, int] = OrderedDict()
        self.uses: dict[Key, Use] = {}
        self.gone: OrderedDict[Key, Use] = OrderedDict()
        self.size = self.missed = 0

    def leave(self, key: Key, history: int) -> None:
        if key in self.held:
            self.size -= self.held.pop(key)
            use = self.uses.pop(key)
            if history:
                self.gone[key] = use
                if len(self.gone) > history:
                    self.gone.popitem(last=False)


class _Shadows:
    """What each of a guard's rules would have held."""

    def __init__(self, guard: Guarded) -> None:
        self.guard = guard
        self._shadows = (_Shadow(), _Shadow())

    def touch(self, key: Key, size: int, *, read: int | None = None, pending: bool = False) -> None:
        for shadow in self._shadows:
            if key not in shadow.held:
                if read is not None and not pending:
                    shadow.missed += 1
                shadow.held[key] = size
                shadow.size += size
                shadow.uses[key] = shadow.gone.pop(key, Use(key[1]))
            if read is not None:
                shadow.held.move_to_end(key)
                shadow.uses[key] = shadow.uses[key].read(read)

    def trim(self, step: int, budget: int | None, entries: int | None, spare: float, history: int) -> None:
        for shadow, rule in zip(self._shadows, self.guard.rules, strict=True):
            for key in _victims(step, rule, shadow.held, shadow.uses, shadow.size, len(shadow.held),
                                budget, entries, spare, shadow.held.__getitem__):
                shadow.leave(key, history)

    def resident_keys(self) -> Iterator[Key]:
        for shadow in self._shadows:
            yield from shadow.held

    def expire(self, key: Key, history: int) -> None:
        for shadow in self._shadows:
            shadow.leave(key, history)

    def advance(self, step: int, reads: Sequence[Key], elapsed: int) -> None:
        fade = 1.0 - 1.0 / self.guard.window
        self.guard.seen(step, reads)
        for index, shadow in enumerate(self._shadows):
            self.guard.misses[index] = (fade * self.guard.misses[index] + shadow.missed) * fade ** (elapsed - 1)
            shadow.missed = 0


class ScratchpadReference(Scratchpad):
    """The scratchpad with its names and times in Python."""

    step: int = 0

    def _open(self) -> None:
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


class WorkingMemoryReference(WorkingMemory):
    """The memory with all its state in Python."""

    step: int = 0
    paging: Paging = Paging()
    resident_bytes: int | None = None
    resident_entries: int | None = None
    spare: float = 0.0
    reader: str | None = None
    keeping: Keeping | None = None
    ahead: Ahead | None = None

    def __init__(self, capacities: Mapping[str, int | None], notes: int | None = 64, *, store: Store | SQLiteStore | IndexedStore | None = None,
                 codecs: Mapping[str, Codec] | None = None, resident_bytes: int | None = None,
                 resident_entries: int | None = None, log: int = 0, keeping: Keeping | None = None, ahead: Ahead | None = None,
                 spare: float = 0.0) -> None:
        self._check(capacities, store, codecs, resident_bytes, resident_entries, spare)
        self.resident_entries = resident_entries
        self.capacities = dict(capacities)
        self.store = store
        self._pages = IndexedChannels(store) if isinstance(store, IndexedStore) else store
        self.resident_bytes, self.paging = resident_bytes, Paging()
        self.step = 0 if self._pages is None else self._pages.clock()
        self.scratch = Scratchpad(notes)
        self.scratch.step = self.step
        self.reader: str | None = None
        self.keeping, self.ahead, self.spare = keeping, ahead, spare
        self._shadowed: _Shadows | None = None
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

    def _close_store(self) -> None:
        return None

    def _shadows(self, guard: Guarded) -> _Shadows:
        if self._shadowed is None or self._shadowed.guard is not guard:
            self._shadowed = _Shadows(guard)
        return self._shadowed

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
                keys.extend(self._shadows(self.keeping).resident_keys())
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
            self._shadows(self.keeping).advance(previous, reads, following - previous)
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
            self._shadows(self.keeping).trim(self.step, self.resident_bytes, self.resident_entries, self.spare,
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
                self._shadows(self.keeping).touch((channel, self.step), len(encoded))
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
            self._shadows(self.keeping).expire((channel, step), self.accesses.maxlen or 0)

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

    def use(self, channel: str, step: int) -> Use | None:
        key = channel, step
        return self._uses.get(key, self._gone.get(key))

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
                            self._shadows(self.keeping).touch((channel, other), len(encoded))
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
            self._shadows(self.keeping).touch(address, len(encoded), read=self.step, pending=address in self._unwritten)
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


class GroupsReference(Groups[Item]):
    """``Groups`` in Python alone, which the kernel's counts are compared with."""

    def _open(self) -> None:
        self._uses: OrderedDict[Item, int] = OrderedDict()
        self._with: dict[Item, Counter[Item]] = {}

    def together(self, items: Sequence[Item]) -> None:
        """Count items used together. Only the first few of a long run are counted with each other."""
        items = tuple(dict.fromkeys(items))[:self.most]
        for item in items:
            self._uses[item] = self._uses.pop(item, 0) + 1
            if len(items) > 1:
                counts = self._with.setdefault(item, Counter())
                counts.update(other for other in items if other != item)
                if len(counts) > 4 * self.partners:
                    self._with[item] = Counter(dict(counts.most_common(2 * self.partners)))
        while len(self._uses) > self.items:
            self._with.pop(self._uses.popitem(last=False)[0], None)

    def of(self, item: Item) -> tuple[Item, ...]:
        """The partners of an item."""
        uses, counts = self._uses.get(item, 0), self._with.get(item)
        if counts is None:
            return ()
        floor = max(self.least, self.share * uses)
        return tuple(other for other, count in counts.most_common(self.partners) if count >= floor)
