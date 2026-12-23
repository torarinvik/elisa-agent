"""Which entries to keep resident and which to fetch ahead: the rules a memory asks, and their lessons (§85).

Which entries are resident changes what a read costs and never what it gives (§64.10), so these rules may be
learned. A ``Keeping`` foretells how long each resident entry waits for its next read, and the memory moves out
the one that waits longest (§85.1). An ``Ahead`` names entries to fetch with one that was missed. ``Recent`` and
``ReadTogether`` are the fixed rules; learned ones are installed from packages. ``hindsight`` turns a log of
accesses into what a ``Keeping`` should have foretold, with no judgement or payment (§85.2).
"""
from __future__ import annotations

from array import array
from collections.abc import Hashable, Iterable, Iterator, Sequence
from dataclasses import dataclass, fields
from itertools import count
from typing import Generic, Protocol, TypeVar

from nca import native

#: How many of an entry's latest reads its ``Use`` recalls.
RECALLED = 4

Item = TypeVar("Item", bound=Hashable)


@dataclass(frozen=True, slots=True, weakref_slot=True)
class Access:
    """One read or write of an entry: at which step, which entry, by whom, and, of a read, whether the entry was
    resident."""

    step: int
    channel: str
    address: int
    reader: str | None
    resident: bool
    wrote: bool = False

    # Keep the named state of logs written before Access used slots.
    def __getstate__(self) -> dict[str, object]:
        return {field.name: getattr(self, field.name) for field in fields(self)}

    def __setstate__(self, state: dict[str, object]) -> None:
        for field in fields(self):
            object.__setattr__(self, field.name, state[field.name])


@dataclass(frozen=True)
class Use:
    """An entry's own past, which is all a rule may turn on (§85.3): the step it was written at, how often it
    was read, and the steps of its latest reads, the newest first."""

    written: int
    reads: int = 0
    last: tuple[int, ...] = ()

    def read(self, step: int) -> Use:
        """The use after a read at a step."""
        return Use(self.written, self.reads + 1, (step, *self.last[:RECALLED - 1]))

    @property
    def touched(self) -> int:
        """The step of the latest read, or of the writing where there was none."""
        return self.last[0] if self.last else self.written


Key = tuple[str, int]


class Keeping(Protocol):
    """Foretells, at a step, how many steps each of some entries waits for its next read, and is shown what each
    step read. The keys only name the entries, for a rule that follows up what it foretold; what is foretold of
    an entry may turn on its use alone (§85.3)."""

    def foretell(self, step: int, keys: Sequence[Key], uses: Sequence[Use]) -> Sequence[float]: ...

    def seen(self, step: int, reads: Sequence[Key]) -> None: ...


class Recent:
    """The fixed rule: an entry waits as long as it has gone unread, so the one read longest ago moves out."""

    def foretell(self, step: int, keys: Sequence[Key], uses: Sequence[Use]) -> Sequence[float]:
        return [step - use.touched for use in uses]

    def seen(self, step: int, reads: Sequence[Key]) -> None:
        return None


class Guarded:
    """Follow the candidate while its discounted miss count beats the fixed rule (§85.5).

    The memory that follows a guard keeps what each rule would have held, by
    ordered admissions and reads, with the same limits and history capacity as
    the live cache, and counts what each would have missed in ``misses``. With
    prefetch, both observe the extra pages fetched by the live policy. Use one
    guard per memory and rules whose predictions do not mutate their state.
    """

    def __init__(self, rule: Keeping, fixed: Keeping | None = None, *, window: int = 500) -> None:
        if type(window) is not int or window < 1:
            raise ValueError("window must be a positive number of steps")
        self.rules, self.window = (rule, Recent() if fixed is None else fixed), window
        self.misses = [0.0, 0.0]

    @property
    def trusted(self) -> bool:
        """Whether the rule is followed now."""
        return self.misses[0] < self.misses[1]

    def foretell(self, step: int, keys: Sequence[Key], uses: Sequence[Use]) -> Sequence[float]:
        return self.rules[0 if self.trusted else 1].foretell(step, keys, uses)

    def seen(self, step: int, reads: Sequence[Key]) -> None:
        for rule in self.rules if reads else ():
            rule.seen(step, reads)


class Ahead(Protocol):
    """Is shown what each step read, and names the entries of a channel to fetch with one that was missed."""

    def seen(self, step: int, reads: Sequence[Key]) -> None: ...

    def after(self, channel: str, address: int) -> Iterable[int]: ...


class Groups(Generic[Item]):
    """Counts of what is used together (§85.4), of entries, experts or anything else that can be a key.

    ``of`` gives the partners an item was used with in at least ``share`` of its uses and ``least`` times, the
    most frequent first and ``partners`` at most. An item may be a partner of many. Counts are kept for the
    ``items`` used most lately. A kernel counts, by numbers given to the items here; without one this makes a
    ``GroupsReference``.
    """

    def __new__(cls, *_: object, **__: object) -> Groups[Item]:
        if cls is Groups and native.load("working_memory") is None:
            from nca.memory.working_reference import GroupsReference
            return super().__new__(GroupsReference)
        return super().__new__(cls)

    def __init__(self, *, partners: int = 8, share: float = 0.5, least: int = 2, items: int = 65536,
                 together: int = 16) -> None:
        self.partners, self.share, self.least, self.items, self.most = partners, share, least, items, together
        self._open()

    def _open(self) -> None:
        self._kernel = native.load("working_memory")
        self._counts = self._kernel.open_groups()
        self._numbers: dict[Item, int] = {}
        self._labels: dict[int, Item] = {}
        self._next, self._room = count(), 1024

    def replay_into(self, steps: array[int] | memoryview, trace: array[int] | memoryview,
                    output: array[int] | memoryview) -> int:
        """Rank partners from an independent trace using this policy's limits.

        Start empty and leave the interactive counters unchanged. Use disjoint
        contiguous signed 64-bit buffers. Pair each page code with a nonnegative
        nondecreasing step. As in ResidencyReplay, writes use complemented codes
        and do not count as reads. Reserve one row of ``partners`` cells per page.
        The result counts all qualifying entries across rows, padded with -1.
        """
        kernel = native.load("residency")
        if kernel is None:
            raise ImportError("packed group replay requires the native Elisa extension")
        count: int = kernel.read_groups(steps, trace, output, self.partners, self.share,
                                       self.least, self.items, self.most)
        return count

    def _number(self, item: Item) -> int:
        number = self._numbers.get(item)
        if number is None:
            number = self._numbers[item] = next(self._next)
            self._labels[number] = item
        return number

    def together(self, items: Sequence[Item]) -> None:
        """Count items used together. Only the first few of a long run are counted with each other."""
        self._kernel.count_together(self._counts, array("q", map(self._number, items)), self.partners, self.items, self.most)
        if len(self._labels) > self._room:
            # Forget the items that no count mentions, each time as many again have come.
            self._labels = {number: self._labels[number] for number in self._kernel.grouped_items(self._counts)}
            self._numbers = dict(zip(self._labels.values(), self._labels))
            self._room = 2 * len(self._labels) + 1024

    def of(self, item: Item) -> tuple[Item, ...]:
        """The partners of an item."""
        number = self._numbers.get(item)
        if number is None:
            return ()
        return tuple(map(self._labels.__getitem__, self._kernel.partners_of(
            self._counts, number, self.partners, self.share, self.least)))


class ReadTogether:
    """The fixed rule for fetching ahead: with a missed entry, fetch the entries of its channel it was read
    together with (§85.4)."""

    def __init__(self, groups: Groups[tuple[str, int]] | None = None) -> None:
        self.groups: Groups[tuple[str, int]] = Groups() if groups is None else groups

    def prefetch_into(self, channels: array[int] | memoryview, eligible: bytes | bytearray | memoryview,
                      rows: array[int] | memoryview, misses: array[int] | memoryview,
                      output: array[int] | memoryview) -> int:
        """Select partners for independent misses against one fixed snapshot.

        Index pages by dense code. Supply a channel ID and a byte per page
        (nonzero for served, nonresident pages), plus Groups.replay_into rows.
        Each miss produces one row of groups.partners codes padded with -1.
        Use disjoint contiguous signed 64-bit buffers except for eligibility.
        Return the total number selected without updating residency.
        """
        kernel = native.load("residency")
        if kernel is None:
            raise ImportError("packed prefetch requires the native Elisa extension")
        count: int = kernel.prefetch(channels, eligible, rows, misses, output, self.groups.partners)
        return count

    def replay_into(self, channels: array[int] | memoryview, sizes: array[int] | memoryview,
                    rows: array[int] | memoryview, requests: array[int] | memoryview,
                    fetched: array[int] | memoryview, *, budget: int, entries: int) -> int:
        """Replay dependent reads from a cold cache, returning demand hits.

        Supply disjoint signed 64-bit buffers. Dense page codes must increase
        with address within each channel. All pages are served throughout.
        Rows are fixed Groups.replay_into rankings. Each request writes zero
        for a hit, otherwise the number fetched including the demanded page.
        The simulation accounts for bytes and entries without reading payloads.
        """
        kernel = native.load("residency")
        if kernel is None:
            raise ImportError("prefetch replay requires the native Elisa extension")
        hits: int = kernel.replay_prefetch(channels, sizes, rows, requests, fetched,
                                           self.groups.partners, budget, entries)
        return hits

    def seen(self, step: int, reads: Sequence[Key]) -> None:
        self.groups.together(reads)

    def after(self, channel: str, address: int) -> Iterable[int]:
        return [other for name, other in self.groups.of((channel, address)) if name == channel]


@dataclass(frozen=True)
class Lesson:
    """What a ``Keeping`` should have foretold of an entry from ``since`` on: that it next be read ``wait`` steps
    later. Where ``known`` is false the log ended first and the wait was at least that."""

    use: Use
    since: int
    wait: int
    known: bool


def hindsight(accesses: Iterable[Access], end: int) -> Iterator[Lesson]:
    """The lessons of a log that ends at step ``end`` (§85.2), one for each stretch between an entry's writing or
    reading and its next reading. Entries the log does not show written are taken up at their first read."""
    uses: dict[tuple[str, int], Use] = {}
    for access in accesses:
        key = access.channel, access.address
        use = uses.get(key)
        if access.wrote or use is None:
            uses[key] = Use(access.address) if access.wrote else Use(access.address).read(access.step)
            continue
        yield Lesson(use, use.touched, access.step - use.touched, True)
        uses[key] = use.read(access.step)
    for use in uses.values():
        yield Lesson(use, use.touched, end - use.touched, False)
