"""The store of results as Python kept it, by which the kernel's is tested."""

from __future__ import annotations

from collections import OrderedDict
from dataclasses import replace
from collections.abc import Collection
from typing import Any

from nca.cache import CacheStats, Checks

Key = tuple[str, tuple[str, ...]]


class ResultCache:
    def __init__(self, limit: int | None = None, refuted: Collection[str] = ()) -> None:
        self.limit = limit
        self.stats = CacheStats()
        self.checks: dict[str, Checks] = {}
        self.refuted = set(refuted)
        self._entries: OrderedDict[Key, Any] = OrderedDict()

    def __len__(self) -> int:
        return len(self._entries)

    def lookup(self, key: Key) -> tuple[bool, Any]:
        if key in self._entries and key[0] not in self.refuted:
            self._entries.move_to_end(key)
            self.stats = replace(self.stats, hits=self.stats.hits + 1)
            return True, self._entries[key]
        self.stats = replace(self.stats, misses=self.stats.misses + 1)
        return False, None

    def check(self, key: Key, alike: bool) -> bool:
        identity = key[0]
        record = self.checks.get(identity, Checks())
        self.checks[identity] = replace(record, checked=record.checked + 1)
        if alike:
            return True
        self.checks[identity] = replace(self.checks[identity], mismatches=record.mismatches + 1)
        self.refuted.add(identity)
        for other in [k for k in self._entries if k[0] == identity]:
            del self._entries[other]
        return False

    def store(self, key: Key, value: Any) -> None:
        if key[0] in self.refuted:
            return
        self._entries[key] = value
        self._entries.move_to_end(key)
        self.stats = replace(self.stats, stored=self.stats.stored + 1)
        while self.limit is not None and len(self._entries) > self.limit:
            self._entries.popitem(last=False)
