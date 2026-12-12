"""Which entries to keep resident and which to fetch ahead: the rules a memory asks, and their lessons (§85).

Which entries are resident changes what a read costs and never what it gives (§64.10), so these rules may be
learned. A ``Keeping`` foretells how long each resident entry waits for its next read, and the memory moves out
the one that waits longest (§85.1). An ``Ahead`` names entries to fetch with one that was missed. ``Recent`` and
``ReadTogether`` are the fixed rules; learned ones are installed from packages. ``hindsight`` turns a log of
accesses into what a ``Keeping`` should have foretold, with no judgement or payment (§85.2).
"""
from __future__ import annotations

from collections import Counter, OrderedDict
from collections.abc import Hashable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from typing import Generic, Protocol, TypeVar

#: How many of an entry's latest reads its ``Use`` recalls.
RECALLED = 4

Item = TypeVar("Item", bound=Hashable)


@dataclass(frozen=True)
class Access:
    """One read or write of an entry: at which step, which entry, by whom, and, of a read, whether the entry was
    resident."""

    step: int
    channel: str
    address: int
    reader: str | None
    resident: bool
    wrote: bool = False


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
    """A rule followed only while it does better than the fixed rule it would replace (§85.5).

    For each of the two rules the names of the entries it would hold resident, were it alone, are kept, with no
    entry's contents. A read of an entry outside a rule's names is a miss it would have had. Misses fade, so
    that about the last ``window`` steps count, and the rule is followed while it has had fewer than the fixed
    one. Each rule is taken to hold as many entries as the memory holds resident.
    """

    def __init__(self, rule: Keeping, fixed: Keeping | None = None, *, window: int = 500) -> None:
        self.rules, self.window = (rule, Recent() if fixed is None else fixed), window
        self.misses = [0.0, 0.0]
        self._uses: dict[Key, Use] = {}
        self._held: tuple[dict[Key, None], dict[Key, None]] = ({}, {})

    @property
    def trusted(self) -> bool:
        """Whether the rule is followed now."""
        return self.misses[0] < self.misses[1]

    def foretell(self, step: int, keys: Sequence[Key], uses: Sequence[Use]) -> Sequence[float]:
        new = [(key, use) for key, use in zip(keys, uses) if key not in self._uses]
        self._uses.update(new)
        waits: Sequence[float] = ()
        for which, (rule, held) in enumerate(zip(self.rules, self._held)):
            held.update((key, None) for key, _ in new)
            over = len(held) - max(1, len(keys) - 1)
            if over > 0:
                names = list(held)
                said = rule.foretell(step, names, [self._uses[name] for name in names])
                for place in sorted(range(len(names)), key=lambda place: -said[place])[:over]:
                    del held[names[place]]
            if which == (0 if self.trusted else 1):
                waits = rule.foretell(step, keys, uses)
        for key in [key for key in self._uses if key not in self._held[0] and key not in self._held[1]]:
            del self._uses[key]
        return waits

    def seen(self, step: int, reads: Sequence[Key]) -> None:
        fade = 1.0 - 1.0 / self.window
        for which, (rule, held) in enumerate(zip(self.rules, self._held)):
            rule.seen(step, reads)
            missed = [key for key in reads if key not in held]
            held.update((key, None) for key in missed)
            self.misses[which] = fade * self.misses[which] + len(missed)
        for key in reads:
            self._uses[key] = self._uses.get(key, Use(key[1])).read(step)


class Ahead(Protocol):
    """Is shown what each step read, and names the entries of a channel to fetch with one that was missed."""

    def seen(self, step: int, reads: Sequence[Key]) -> None: ...

    def after(self, channel: str, address: int) -> Iterable[int]: ...


class Groups(Generic[Item]):
    """Counts of what is used together (§85.4), of entries, experts or anything else that can be a key.

    ``of`` gives the partners an item was used with in at least ``share`` of its uses and ``least`` times, the
    most frequent first and ``partners`` at most. An item may be a partner of many. Counts are kept for the
    ``items`` used most lately.
    """

    def __init__(self, *, partners: int = 8, share: float = 0.5, least: int = 2, items: int = 65536,
                 together: int = 16) -> None:
        self.partners, self.share, self.least, self.items, self.most = partners, share, least, items, together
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


class ReadTogether:
    """The fixed rule for fetching ahead: with a missed entry, fetch the entries of its channel it was read
    together with (§85.4)."""

    def __init__(self, groups: Groups[tuple[str, int]] | None = None) -> None:
        self.groups: Groups[tuple[str, int]] = Groups() if groups is None else groups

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
