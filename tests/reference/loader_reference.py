"""An expert store within a budget, written in Python: what the tests compare the kernel's with."""

from __future__ import annotations

import time
from collections import OrderedDict
from dataclasses import replace
from numbers import Integral
from types import MappingProxyType
from typing import Any, Mapping

from nca.loader import LazyExpert, StoreStats, route_experts
from nca.planner import Plan


class ExpertStore:
    def __init__(self, budget: int | None = None) -> None:
        self._loading = False
        self._pin_owners: dict[str, LazyExpert] = {}
        self.budget = budget
        self._resident: OrderedDict[str, tuple[Any, int]] = OrderedDict()
        self._resident_bytes = 0
        self._owners: dict[str, LazyExpert] = {}
        self._pinned: frozenset[str] = frozenset()
        self.stats = StoreStats()

    @property
    def budget(self) -> int | None:
        return self._budget

    @budget.setter
    def budget(self, value: int | None) -> None:
        self._check_not_loading()
        if value is not None and (isinstance(value, bool) or not isinstance(value, Integral) or value < 0):
            raise ValueError("store budget must be a nonnegative integer or None")
        if value is not None and hasattr(self, "_resident") and self.resident_bytes > value:
            raise ValueError("store budget cannot be less than resident bytes")
        if value is not None and sum(expert.size for expert in self._pin_owners.values()) > value:
            raise ValueError("store budget cannot be less than the pinned route")
        self._budget = None if value is None else int(value)

    @property
    def resident(self) -> Mapping[str, tuple[Any, int]]:
        """Read-only view of currently loaded implementations and declared sizes."""
        return MappingProxyType(self._resident)

    @property
    def resident_bytes(self) -> int:
        return self._resident_bytes

    @property
    def pinned(self) -> frozenset[str]:
        return self._pinned

    def prepare(self, route: Plan, *, eager: bool = True) -> None:
        """Pin ``route``'s experts, optionally loading them immediately.

        With ``eager=False``, route experts load on invocation and remain pinned;
        the full route must still fit the budget. Existing non-route residents
        are evicted only when space is needed.

        On load failure, restore old pending pins and surviving resident pins
        where their references have not been claimed by another expert.
        Evictions and successful partial loads are not rolled back.
        """
        self._check_not_loading()
        experts: dict[str, LazyExpert] = {}
        for expert in route_experts(route):
            if expert.store is not self:
                raise ValueError("expert belongs to a different store")
            key = expert.manifest.ref
            if (key in experts and experts[key] is not expert) or (
                    key in self._owners and self._owners[key] is not expert):
                raise ValueError(f"conflicting expert definitions for {key}")
            experts[key] = expert
        required = sum(e.size for e in experts.values())
        if self.budget is not None and required > self.budget:
            raise MemoryError(f"route requires {required} B, exceeding the {self.budget} B store budget")
        previous_pins = self.pinned
        previous_owners = self._pin_owners
        previously_pending = previous_pins.difference(self._resident)
        self._pinned = frozenset(experts)
        self._pin_owners = experts
        if not eager:
            return
        try:
            missing = [e for key, e in experts.items() if key not in self._resident]
            self._make_room(sum(e.size for e in missing))
            for expert in missing:
                self.acquire(expert)
        except BaseException:
            # Evicted implementations cannot be restored without reloading them.
            self._pinned = frozenset(
                key for key in previous_pins
                if (key in self._resident and self._owners[key] is previous_owners[key])
                or (key in previously_pending and key not in self._resident))
            self._pin_owners = {key: previous_owners[key] for key in self.pinned}
            raise

    def _make_room(self, size: int) -> None:
        if self.budget is None or self.resident_bytes + size <= self.budget:
            return
        needed = self.resident_bytes + size - self.budget
        victims: list[str] = []
        released = 0
        for key, (_, resident_size) in self._resident.items():
            if key not in self.pinned:
                victims.append(key)
                released += resident_size
                if released >= needed:
                    break
        if released < needed:
            raise MemoryError(f"pinned experts leave no room for {size} B")
        for victim in victims:
            self._resident_bytes -= self._resident[victim][1]
            del self._resident[victim]
            del self._owners[victim]
            self.stats = replace(self.stats, evictions=self.stats.evictions + 1)

    def acquire(self, expert: LazyExpert) -> Any:
        self._check_not_loading()
        if expert.store is not self:
            raise ValueError("expert belongs to a different store")
        key = expert.manifest.ref
        if key in self._pin_owners and self._pin_owners[key] is not expert:
            raise ValueError(f"conflicting expert definitions for {key}")
        if key in self._resident:
            if self._owners[key] is not expert:
                raise ValueError(f"conflicting expert definitions for {key}")
            self._resident.move_to_end(key)
            return self._resident[key][0]
        if self.budget is not None and expert.size > self.budget:
            raise MemoryError(f"{key} ({expert.size} B) exceeds the store budget")
        self._make_room(expert.size)
        start = time.perf_counter()
        self._loading = True
        try:
            implementation = expert.load()
            if not callable(getattr(implementation, "invoke", None)):
                raise TypeError(f"loader for {key} must return an implementation with an invoke method")
            accounting = getattr(implementation, "accounts_inside", False)
            if type(accounting) is not bool or accounting != expert.accounts_inside:
                raise ValueError(f"loader for {key} changed its declared internal accounting")
        finally:
            self._loading = False
        self.stats = replace(self.stats, load_seconds=self.stats.load_seconds + time.perf_counter() - start)
        self.stats = replace(self.stats, loads=self.stats.loads + 1)
        self.stats = replace(self.stats, loaded_bytes=self.stats.loaded_bytes + expert.size)
        self.stats = replace(self.stats, loaded_ids=self.stats.loaded_ids | {expert.manifest.module_id})
        self._resident[key] = (implementation, expert.size)
        self._resident_bytes += expert.size
        self._owners[key] = expert
        self.stats = replace(self.stats, peak_bytes=max(self.stats.peak_bytes, self.resident_bytes))
        return implementation

    def _check_not_loading(self) -> None:
        if self._loading:
            raise RuntimeError("expert loaders cannot re-enter their own store")
