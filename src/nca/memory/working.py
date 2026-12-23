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

from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from operator import index
from threading import RLock
from typing import TYPE_CHECKING, TypeVar, cast, overload

from nca import native
from nca.memory.backend import MemoryBackend
from nca.memory.channels import Store
from nca.memory.indexed import CachedPageReadResult, IndexedStore
from nca.memory.keeping import Access, Ahead, Guarded, Keeping, Recent, Use
from nca.memory.records import MemoryRecord
from nca.memory.replay import ResidencyReport, _Policy
from nca.objects import Ref

if TYPE_CHECKING:
    from nca.memory.store import Store as SQLiteStore

Result = TypeVar("Result")
_NATIVE = native.load("working_memory")
_NOTHING = array("q")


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
    A kernel keeps the names and the times; without one this makes a ``ScratchpadReference``.
    """

    def __new__(cls, *_: object, **__: object) -> Scratchpad:
        if _NATIVE is None and cls is Scratchpad:
            from nca.memory.working_reference import ScratchpadReference
            return super().__new__(ScratchpadReference)
        return super().__new__(cls)

    def __init__(self, capacity: int | None = 64) -> None:
        if capacity is not None and (type(capacity) is not int or capacity < 1):
            raise ValueError("a scratchpad's capacity must be a positive number of notes or None")
        self.capacity = capacity
        self._open()

    def _open(self) -> None:
        self._names = _NATIVE.open_notes(-1 if self.capacity is None else self.capacity)
        self._items: dict[int, object] = {}

    @property
    def step(self) -> int:
        """The step the pad is at."""
        step: int = _NATIVE.note_step(self._names)
        return step

    @step.setter
    def step(self, step: int) -> None:
        _NATIVE.set_note_step(self._names, step)

    def _number(self, name: str) -> int:
        number: int = _NATIVE.note(self._names, name.encode())
        if number < 0:
            raise KeyError(name)
        return number

    def note(self, name: str, item: object, life: int | None = None) -> None:
        """Leave a note at this step. With a ``life`` it is held at this step and the ``life - 1`` after it;
        with none, until it is written again or dropped. ``MemoryError`` where the pad is full."""
        if life is not None and (type(life) is not int or life < 1):
            raise ValueError("a note's life must be a positive number of steps")
        number = _NATIVE.write_note(self._names, name.encode(), -1 if life is None else life)
        if number < 0:
            raise MemoryError(f"the scratchpad holds its {self.capacity} notes")
        self._items[number] = item

    def __contains__(self, name: str) -> bool:
        return _NATIVE.note(self._names, name.encode()) >= 0

    def read(self, name: str) -> object:
        """What is noted under a name; ``KeyError`` where nothing is."""
        return self._items[self._number(name)]

    def age(self, name: str) -> int:
        """How many steps ago the note under a name was written; ``KeyError`` where nothing is."""
        age: int = _NATIVE.note_age(self._names, self._number(name))
        return age

    def drop(self, name: str) -> None:
        """Let go of the note under a name, if there is one."""
        number = _NATIVE.note(self._names, name.encode())
        if number >= 0:
            _NATIVE.drop_note(self._names, number)
            del self._items[number]

    def advance(self, step: int) -> None:
        """Go to a step, letting go of every note as old as its life."""
        for number in _NATIVE.advance_notes(self._names, step):
            del self._items[number]


class AccessLog(Sequence[Access]):
    """The latest reads and writes of a memory's pages, the oldest first and ``maxlen`` at most."""

    def __init__(self, memory: WorkingMemory, maxlen: int) -> None:
        self._memory, self.maxlen = memory, maxlen

    def __len__(self) -> int:
        count: int = self._memory._call(_NATIVE.access_count)
        return count

    @overload
    def __getitem__(self, place: int) -> Access: ...

    @overload
    def __getitem__(self, place: slice) -> Sequence[Access]: ...

    def __getitem__(self, place: int | slice) -> Access | Sequence[Access]:
        places = range(len(self))[place]
        if isinstance(places, range):
            read = self._read(places.start, len(places)) if places.step == 1 else [self._read(at, 1)[0] for at in places]
            return read
        return self._read(places, 1)[0]

    def _read(self, first: int, count: int) -> list[Access]:
        columns = self._memory._call(_NATIVE.accesses, first if count else 0, count)
        names, readers = tuple(self._memory.capacities), dict[int, str | None]({-1: None})
        for reader in set(columns[3::6]).difference(readers):
            readers[reader] = self._memory._call(_NATIVE.reader_name, reader).decode()
        return [Access(step, names[channel], address, readers[reader], bool(resident), bool(wrote))
                for step, channel, address, reader, resident, wrote in zip(*[iter(columns)] * 6, strict=True)]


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
    rule that is dear to ask is asked less often. A kernel holds the memory's state and
    decides what stays, and calls back the rules and codecs of the host; what is written to a channel without a
    codec stays Python's object. Without a kernel, or on an SQLite store, this makes a ``WorkingMemoryReference``.
    """

    def __new__(cls, *_: object, store: object = None, **__: object) -> WorkingMemory:
        if cls is WorkingMemory and (_NATIVE is None or not (store is None or isinstance(store, Store | IndexedStore))):
            from nca.memory.working_reference import WorkingMemoryReference
            return super().__new__(WorkingMemoryReference)
        return super().__new__(cls)

    def __init__(self, capacities: Mapping[str, int | None], notes: int | None = 64, *, store: Store | SQLiteStore | IndexedStore | None = None,
                 codecs: Mapping[str, Codec] | None = None, resident_bytes: int | None = None,
                 resident_entries: int | None = None, log: int = 0, keeping: Keeping | None = None, ahead: Ahead | None = None,
                 spare: float = 0.0) -> None:
        self._check(capacities, store, codecs, resident_bytes, resident_entries, spare)
        self.store = store
        self._lock = RLock()
        budget = (-1 if resident_bytes is None else resident_bytes, -1 if resident_entries is None else resident_entries,
                  float(spare), max(0, index(log)))
        if store is None:
            self._handle = _NATIVE.open_memory(*budget)
        else:
            shared = isinstance(store, Store)
            pages = store.store if isinstance(store, Store) else cast(IndexedStore, store)
            if isinstance(store, Store):
                store._check_open()
                store._memories.add(self)
            self._handle = self._refusing(_NATIVE.open_stored, pages._path, not shared, pages._budget, *budget)
        self._budget: tuple[int, int, float] = budget[:3]
        self.capacities: dict[str, int | None] = {}
        self._places: dict[str, int] = {}
        self._codecs: dict[str, Codec] = {}
        self._items: dict[int, Entry] = {}
        for name, capacity in capacities.items():
            self._add(name, capacity, (codecs or {}).get(name))
        self.scratch = Scratchpad(notes)
        self.scratch.step = self.step
        self.accesses: Sequence[Access] = AccessLog(self, budget[3])
        self._reader: str | None = None
        self._keeping, self._ahead = keeping, ahead
        self._follow()

    @staticmethod
    def _check(capacities: Mapping[str, int | None], store: object, codecs: Mapping[str, Codec] | None,
               resident_bytes: int | None, resident_entries: int | None, spare: float) -> None:
        if any(capacity is not None and (type(capacity) is not int or capacity < 1)
               for capacity in capacities.values()):
            raise ValueError("a channel's capacity must be a positive number of steps or None")
        if resident_bytes is not None and (type(resident_bytes) is not int or resident_bytes < 0):
            raise ValueError("the resident budget must be a nonnegative number of bytes or None")
        if resident_entries is not None and (type(resident_entries) is not int or resident_entries < 0):
            raise ValueError("resident_entries must be a nonnegative integer or None")
        if codecs and (store is None or not set(codecs) <= set(capacities)):
            raise ValueError("codecs are for channels of a memory that has a store")
        if not 0.0 <= spare < 1.0:
            raise ValueError("the spare share of the budget must be at least nought and below one")

    def _refusing(self, function: Callable[..., Result], *arguments: object) -> Result:
        try:
            return function(*arguments)
        except _NATIVE.RootError as error:
            if isinstance(self.store, Store):
                self.store._check_open()
            IndexedStore._raise(error.variant)
            raise

    def _call(self, function: Callable[..., Result], *arguments: object) -> Result:
        """One native call. It lets other threads run while it waits for the disk, so they wait here for the handle."""
        with self._lock:
            return self._refusing(function, self._handle, *arguments)

    def _close_store(self) -> None:
        """The host closed the store: what needs it from now on is refused."""
        self._call(_NATIVE.close_store)

    def _add(self, channel: str, capacity: int | None, codec: Codec | None) -> None:
        self._places[channel] = self._call(_NATIVE.add_channel, channel.encode(), capacity or 0, codec is not None)
        self.capacities[channel] = capacity
        if codec is not None:
            self._codecs[channel] = codec

    @property
    def step(self) -> int:
        """The step the memory is at."""
        step: int = self._call(_NATIVE.step)
        return step

    @property
    def paging(self) -> Paging:
        """What the paged channels hold in RAM now, and what reading from the store has cost so far."""
        found = self._call(_NATIVE.paging)
        return Paging(found["resident_bytes"], found["resident_entries"], found["disk_reads"], found["misses"],
                      found["fetched_ahead"], found["disk_microseconds"] * 1e-6)

    @property
    def resident_bytes(self) -> int | None:
        """The most encoded bytes the pages may take in RAM."""
        return None if self._budget[0] < 0 else self._budget[0]

    @resident_bytes.setter
    def resident_bytes(self, limit: int | None) -> None:
        self._limit(-1 if limit is None else limit, self._budget[1], self._budget[2])

    @property
    def resident_entries(self) -> int | None:
        """The most pages there may be in RAM."""
        return None if self._budget[1] < 0 else self._budget[1]

    @resident_entries.setter
    def resident_entries(self, limit: int | None) -> None:
        self._limit(self._budget[0], -1 if limit is None else limit, self._budget[2])

    @property
    def spare(self) -> float:
        """The share of the budget that is freed beyond it each time pages leave."""
        return self._budget[2]

    @spare.setter
    def spare(self, share: float) -> None:
        self._limit(*self._budget[:2], share)

    def _limit(self, limit_bytes: int, limit_entries: int, spare: float) -> None:
        self._call(_NATIVE.set_limits, limit_bytes, limit_entries, spare)
        self._budget = limit_bytes, limit_entries, spare

    @property
    def reader(self) -> str | None:
        """Whom the log names as the reader from now on."""
        return self._reader

    @reader.setter
    def reader(self, name: str | None) -> None:
        if name != self._reader:
            if name is None:
                self._call(_NATIVE.no_reader)
            else:
                self._call(_NATIVE.set_reader, name.encode())
            self._reader = name

    @property
    def keeping(self) -> Keeping | None:
        """The rule for which pages leave."""
        return self._keeping

    @keeping.setter
    def keeping(self, rule: Keeping | None) -> None:
        self._keeping = rule
        self._follow()

    @property
    def ahead(self) -> Ahead | None:
        """The rule for which pages to fetch with one that was missed."""
        return self._ahead

    @ahead.setter
    def ahead(self, rule: Ahead | None) -> None:
        self._ahead = rule
        self._follow()

    def _follow(self) -> None:
        """Tell the kernel which rules it knows and which to ask for here."""
        guard = self._keeping if isinstance(self._keeping, Guarded) else None
        self._rules: tuple[Keeping, ...] = guard.rules if guard else () if self._keeping is None else (self._keeping,)
        codes = [1 if type(rule) is Recent else 2 for rule in self._rules] or [0]
        self._asks = 2 in codes
        listened = [rule for rule in self._rules if type(rule) is not Recent]
        self._listeners: list[Keeping | Ahead] = listened if self._ahead is None else [*listened, self._ahead]
        self._call(_NATIVE.follow, codes[0], codes[-1], guard.window if guard else 0, bool(self._listeners))

    def open(self, channel: str, capacity: int | None, codec: Codec | None = None) -> None:
        """Add a channel at this step, for whoever is to write it. It holds from now on what a channel of that
        capacity there from the first step would hold of what is written to it, and no other channel is
        touched (§64.1). With a codec it is paged."""
        if channel in self.capacities:
            raise ValueError(f"channel {channel!r} is already there")
        if capacity is not None and (type(capacity) is not int or capacity < 1):
            raise ValueError("a channel's capacity must be a positive number of steps or None")
        if codec is not None and self.store is None:
            raise ValueError("a paged channel needs a memory that has a store")
        self._add(channel, capacity, codec)

    def advance(self) -> int:
        """Go to the next step, letting go of every entry no channel holds any longer (§64.1) and of every
        note as old as its life (§76.6), and writing what paged channels were written through to the store. The
        writes are on disk, all of them, when this returns. Where it raises, nothing has changed."""
        return self._stepped(*self._call(_NATIVE.advance))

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
        if self.store is None or not self._codecs:
            raise ValueError("encoded steps require paged channels")
        try:
            previous, step, *released = self._call(_NATIVE.advance_encoded, sizes, payload)
        except Exception:
            if self._call(_NATIVE.pending):
                raise ValueError("flush pending writes before advancing encoded steps") from None
            raise
        return step if step == previous else self._stepped(previous, step, *released)

    def _stepped(self, previous: int, step: int, *released: int) -> int:
        for number in released:
            del self._items[number]
        self.scratch.advance(step)
        if self._listeners:
            columns, names = self._call(_NATIVE.step_reads), tuple(self.capacities)
            reads = tuple((names[channel], address) for channel, address in zip(*[iter(columns)] * 2, strict=True))
            for rule in self._listeners if reads else ():
                rule.seen(previous, reads)
        if isinstance(self._keeping, Guarded):
            self._keeping.misses[:] = self._call(_NATIVE.guard_misses)
        self._let_go()
        return step

    def _let_go(self) -> None:
        """Have the host's rules score the pages while the kernel needs them to."""
        while self._asks:
            with self._lock:
                if (asked := self._call(_NATIVE.owed)) < 0:
                    return
                cache, chosen = divmod(asked, 2)
                pages, names = zip(*[iter(self._call(_NATIVE.candidates, cache))] * 9, strict=True), tuple(self.capacities)
                keys, uses = [], []
                for channel, address, written, reads, recalled, *last in pages:
                    keys.append((names[channel], address))
                    uses.append(Use(written, reads, tuple(last[:recalled])))
                self._call(_NATIVE.scored, cache, array("d", self._rules[chosen].foretell(self.step, keys, uses)))

    def flush(self) -> None:
        """Persist pending pages without advancing time. Failed writes remain pending."""
        self._call(_NATIVE.flush)
        self._let_go()

    def write(self, channel: str, item: object, key: bytes | None = None) -> Entry:
        """Write the entry of this step to a channel; a channel has one entry a step. Under a ``key``, the entry
        can be found by it (``newest``)."""
        entry, place, codec = Entry(self.step, item), self._places[channel], self._codecs.get(channel)
        try:
            if codec is None:
                self._items[self._call(_NATIVE.write_entry, place, key is not None, key or b"")] = entry
            else:
                self._call(_NATIVE.write_page, place, bytes(codec.encode(item)), key is not None, key or b"")
        except (_NATIVE.RootError, ValueError) as error:
            refusal = error if isinstance(error, _NATIVE.RootError) else error.__context__
            if isinstance(refusal, _NATIVE.RootError) and refusal.variant == "Refused":
                raise ValueError("this channel already has an entry at this step") from None
            raise
        self._let_go()
        return entry

    def newest(self, channel: str, key: bytes) -> int | None:
        """The newest retained address under a key, including pins and pending writes."""
        find = _NATIVE.newest_page if channel in self._codecs else _NATIVE.newest_entry
        found: int = self._call(find, self._places[channel], key)
        return found if found >= 0 else None

    def serves(self, channel: str, age: int) -> bool:
        """Whether the retention policy serves this nonnegative age (§64.1, §64.9)."""
        serves: bool = self._call(_NATIVE.serves, self._places[channel], age)
        return serves

    def together(self, channels: tuple[str, ...]) -> int | None:
        """The shortest finite retention limit among these channels, or ``None`` if all retain their history."""
        if not channels:
            raise ValueError("at least one channel is required")
        limits = (self.capacities[channel] for channel in channels)
        return min((limit for limit in limits if limit is not None), default=None)

    def _entry(self, channel: str, step: int) -> Entry | None:
        """An available entry, fetched if it is paged and not resident."""
        place, codec = self._places[channel], self._codecs.get(channel)
        if codec is None:
            return self._items.get(self._call(_NATIVE.held_entry, place, step))
        more = _NOTHING
        if self._ahead is not None and self._call(_NATIVE.absent, place, step):
            more = array("q", self._ahead.after(channel, step))
        pages = self._call(_NATIVE.page_at, place, step, more)
        self._let_go()
        return Entry(step, codec.decode(pages[0]["bytes"])) if pages else None

    def use(self, channel: str, step: int) -> Use | None:
        """How a page was used, while it is in RAM or among the ``log`` that left last."""
        columns = self._call(_NATIVE.page_use, self._places[channel], step)
        return Use(columns[0], columns[1], tuple(columns[2:])) if columns else None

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
        place, codec, first = self._places[channel], self._codecs.get(channel), max(0, self.step - steps + 1)
        if codec is None:
            return tuple(self._items[number] for number in self._call(_NATIVE.recent_entries, place, first))
        pages = self._call(_NATIVE.recent_pages, place, first)
        self._let_go()
        return tuple(Entry(page["step"], codec.decode(page["bytes"])) for page in pages)

    def pin(self, channel: str, step: int) -> None:
        """Keep an available entry until it is released (§64.4); ``KeyError`` where it is gone."""
        if self._entry(channel, step) is None:
            raise KeyError(f"channel {channel!r} has nothing available from step {step}")
        place = self._places[channel]
        if channel in self._codecs:
            self._call(_NATIVE.pin_page, place, step)
            self._let_go()
        else:
            self._call(_NATIVE.pin_entry, self._call(_NATIVE.held_entry, place, step))

    def release(self, channel: str, step: int) -> None:
        """Stop keeping a pinned entry; it stays while its channel still holds it."""
        if channel in self._codecs:
            self._call(_NATIVE.release_page, self._places[channel], step)
        else:
            number = self._call(_NATIVE.release_entry, self._places[channel], step)
            if number >= 0:
                del self._items[number]

    def keep(self, channel: str, step: int, backend: MemoryBackend, record: Callable[[Entry], MemoryRecord]) -> Ref:
        """Append a host-encoded snapshot of an available entry as an independent record (§64.4)."""
        return backend.append(record(Entry(step, self.at(channel, step))))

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
        self._check_batch(resident_entries)
        return self._batch(_NATIVE.read_encoded_into, points, rows, payload, resident_entries)

    def read_and_replay_into(self, points: array[int] | memoryview, rows: array[int] | memoryview,
                             payload: bytearray | memoryview, budgets: Sequence[int], *,
                             resident_entries: int) -> tuple[CachedPageReadResult, ResidencyReport]:
        """Read indexed pages and compare cold byte budgets on the same snapshot.

        Follow read_encoded_into for buffer layout and ownership. Each simulation
        uses the remaining entry limit, counts pending pages as ordinary reads
        and ignores missing pages. The receipt describes the actual read.
        """
        self._check_batch(resident_entries)
        policy = _Policy(len(points) // 2, budgets, None)
        misses = array("q", [0]) * len(policy.budgets)
        result = self._batch(_NATIVE.read_and_replay_into, points, rows, payload, resident_entries, policy.budgets, misses)
        return result, policy.report(result["rows"], misses)

    def _check_batch(self, resident_entries: int) -> None:
        if self.store is None or not self._codecs:
            raise ValueError("encoded reads require paged channels")
        if type(resident_entries) is not int or resident_entries < 0:
            raise ValueError("resident_entries must be a nonnegative integer")

    def _batch(self, function: Callable[..., Sequence[int]], *arguments: object) -> CachedPageReadResult:
        clock, rows, size, hits, fetches = self._call(function, *arguments)
        return {"clock": clock, "rows": rows, "bytes": size, "hits": hits, "fetches": fetches}
