"""Counts of what is used together in Python (§85.4), which the kernel's are compared with."""
from __future__ import annotations

from collections import Counter, OrderedDict
from collections.abc import Sequence

from nca.memory.keeping import Groups, Item


class GroupsReference(Groups[Item]):
    """``Groups`` with its counts in Python."""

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
