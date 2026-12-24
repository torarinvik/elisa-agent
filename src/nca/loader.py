"""Lazy experts and a memory-budgeted expert store.

A ``LazyExpert`` carries its manifest (always resident, as planning reads
only manifests) and a loader for its implementation. The implementation is
materialized on first invocation and kept in an ``ExpertStore``, which holds
at most ``budget`` bytes and evicts the least recently used experts first.

Before executing a route the caller may call ``ExpertStore.prepare``: by
default it loads the route's missing experts, evicting least recently used
experts outside the route as needed. The route's experts stay pinned until
the next ``prepare``; callers may instead defer loading until invocation.
Distinct live wrappers with the same reference
are rejected while an implementation is resident, and conflicting wrappers
in one route are rejected before the store changes. Use distinct versions
for distinct implementations when provenance must distinguish them.
Each lazy expert in a prepared route must belong to the preparing store.
Loaders must not mutate or acquire experts from their own store while loading;
they may use other stores.
Preparation includes declared lazy dependencies. This closure is conservative
for executable scopes; it need not be the smallest set an invocation uses.
Every transition that makes a route resident loads at
least its missing experts, and eager preparation loads exactly those
(``NCA.routeAware_optimal``), so experts shared by consecutive routes are
never reloaded.
``NCA.WellTyped.contracts_subset`` and ``NCA.route_contracts_append`` state
what this relies on: executing a route loads only the experts in it, and
installing experts never adds to an existing route's working set.
These formal results concern declared working sets and direct plan contracts;
the executable dependency closure is checked by lifecycle tests.
"""

from __future__ import annotations

import time
from array import array
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import accumulate, count
from numbers import Integral
from typing import Any, Callable, Mapping

from nca import native
from nca.abi import Demand, Manifest
from nca.planner import Apply, Map, Plan

_MOST = 2**63 - 1
_OWNERS = count()
"""A number for each lazy expert, since several may bear one reference."""


@dataclass(frozen=True)
class StoreStats:
    loads: int = 0
    evictions: int = 0
    loaded_bytes: int = 0
    load_seconds: float = 0.0
    peak_bytes: int = 0
    loaded_ids: frozenset[str] = frozenset()


class _Resident(Mapping[str, tuple[Any, int]]):
    """What an ``ExpertStore`` holds, by reference and in the order of use."""

    def __init__(self, store: ExpertStore) -> None:
        self._store = store

    def __getitem__(self, reference: str) -> tuple[Any, int]:
        kernel, kept = self._store._kernel, self._store._kept
        place = kernel.held(kept, reference)
        if place < 0:
            raise KeyError(reference)
        return self._store._loaded[place], kernel.size(kept, place)

    def __iter__(self) -> Iterator[str]:
        return iter(self._store._names(False))

    def __len__(self) -> int:
        return len(self._store._names(False))


class ExpertStore:
    def __init__(self, budget: int | None = None) -> None:
        self._kernel = native.required("residents")
        self._kept = self._kernel.open_experts(-1)
        self._loaded: dict[int, Any] = {}
        """The implementations by the places the kernel gives them."""
        self._load_seconds, self._loaded_ids = 0.0, set[str]()
        self._budget: int | None = None
        self.budget = budget

    @property
    def budget(self) -> int | None:
        return self._budget

    @budget.setter
    def budget(self, value: int | None) -> None:
        if value is not None and (isinstance(value, bool) or not isinstance(value, Integral) or value < 0):
            raise ValueError("store budget must be a nonnegative integer or None")
        self._asked("limit", "", -1 if value is None else min(int(value), _MOST))
        self._budget = None if value is None else int(value)

    @property
    def stats(self) -> StoreStats:
        """What the store has done so far."""
        return StoreStats(**self._kernel.counts(self._kept), load_seconds=self._load_seconds,
                          loaded_ids=frozenset(self._loaded_ids))

    @property
    def resident(self) -> Mapping[str, tuple[Any, int]]:
        """Read-only view of currently loaded implementations and declared sizes."""
        return _Resident(self)

    @property
    def resident_bytes(self) -> int:
        return self._kernel.held_bytes(self._kept)

    @property
    def pinned(self) -> frozenset[str]:
        return frozenset(self._names(True))

    def _names(self, pinned: bool) -> list[str]:
        found = self._kernel.names(self._kept, pinned)
        ends = found["ends"]
        return [found["names"][start:end].decode() for start, end in zip([0, *ends], ends)]

    def _asked(self, function: str, about: str, *arguments: Any) -> Any:
        try:
            return getattr(self._kernel, function)(self._kept, *arguments)
        except self._kernel.HoldingError as error:
            kind, reason = {
                "Held": (ValueError, "store budget cannot be less than resident bytes"),
                "Pinned": (ValueError, "store budget cannot be less than the pinned route"),
                "Conflict": (ValueError, f"conflicting expert definitions for {about}"),
                "Route": (MemoryError, f"route requires {about}, exceeding the {self.budget} B store budget"),
                "Room": (MemoryError, f"pinned experts leave no room for {about}"),
                "Large": (MemoryError, f"{about} exceeds the store budget"),
                "Loading": (RuntimeError, "expert loaders cannot re-enter their own store"),
                "Shape": (ValueError, "the names, owners and sizes of experts do not fit together")}[error.variant]
            raise kind(reason) from None

    def prepare(self, route: Plan, *, eager: bool = True) -> None:
        """Pin ``route``'s experts, optionally loading them immediately.

        With ``eager=False``, route experts load on invocation and remain pinned;
        the full route must still fit the budget. Existing non-route residents
        are evicted only when space is needed.

        On load failure, restore old pending pins and surviving resident pins
        where their references have not been claimed by another expert.
        Evictions and successful partial loads are not rolled back.
        """
        experts = list({expert.owner: expert for expert in route_experts(route)}.values())
        if any(expert.store is not self for expert in experts):
            raise ValueError("expert belongs to a different store")
        names = [expert.manifest.ref.encode() for expert in experts]
        sizes = [expert.size for expert in experts]
        missing = self._asked("prepare", f"{sum(sizes)} B by {', '.join(e.manifest.ref for e in experts)}", b"".join(names),
                    array("q", accumulate(map(len, names))), array("q", [expert.owner for expert in experts]),
                    array("q", sizes), eager)
        self._let_go()
        if eager:
            try:
                for index in missing:
                    self.acquire(experts[index])
            except BaseException:
                # Evicted implementations cannot be restored without reloading them.
                self._kernel.restore(self._kept)
                raise
            self._kernel.settle(self._kept)

    def _let_go(self) -> None:
        for place in self._kernel.given_up(self._kept):
            del self._loaded[place]

    def acquire(self, expert: LazyExpert) -> Any:
        if expert.store is not self:
            raise ValueError("expert belongs to a different store")
        reference, owner, size = expert.manifest.ref, expert.owner, expert.size
        try:
            place = self._kernel.acquire(self._kept, reference, owner, size)
        except self._kernel.HoldingError:
            place = self._asked("acquire", reference, reference, owner, size)
        if place >= 0:
            return self._loaded[place]
        self._let_go()
        start = time.perf_counter()
        try:
            implementation = expert.load()
            if not callable(getattr(implementation, "invoke", None)):
                raise TypeError(f"loader for {reference} must return an implementation with an invoke method")
            accounting = getattr(implementation, "accounts_inside", False)
            if type(accounting) is not bool or accounting != expert.accounts_inside:
                raise ValueError(f"loader for {reference} changed its declared internal accounting")
        except BaseException:
            self._kernel.failed(self._kept)
            raise
        self._load_seconds += time.perf_counter() - start
        self._loaded_ids.add(expert.manifest.module_id)
        self._loaded[self._kernel.loaded(self._kept, reference, owner, size)] = implementation
        return implementation


class LazyExpert:
    """A module loaded on first use, with a fixed manifest and owning store.

    Optional demand and relevance rules are available before the implementation
    is loaded and must have the same semantics as its corresponding rules.
    """

    def __init__(self, manifest: Manifest, load: Callable[[], Any], size: int,
                 store: ExpertStore, *,
                 demand: Callable[[int, Demand], Demand] | None = None,
                 relevant: Callable[[int, list[Any]], bool] | None = None,
                 identity: str | None = None,
                 dependencies: tuple[LazyExpert, ...] = (), accounts_inside: bool = False) -> None:
        if isinstance(size, bool) or not isinstance(size, Integral) or not 0 <= size <= _MOST:
            raise ValueError("expert size must be a nonnegative integer below 2**63")
        if type(accounts_inside) is not bool:
            raise ValueError("internal accounting declaration must be Boolean")
        self._manifest = manifest
        self._owner = next(_OWNERS)
        self.load = load
        self._size = int(size)
        self._store = store
        self.demand = demand
        self.relevant = relevant
        self.identity = identity
        """The content reference of the expert's object (§28), if it has one."""
        self._accounts_inside = accounts_inside
        """Validated before use; available without materializing the implementation."""
        self._dependencies = tuple(dependencies)

    @property
    def dependencies(self) -> tuple[LazyExpert, ...]:
        """Conservative lazy prerequisites, available before loading."""
        return self._dependencies

    @property
    def accounts_inside(self) -> bool:
        """Declared risk-accounting protocol, readable without loading."""
        return self._accounts_inside

    @property
    def owner(self) -> int:
        """A number that no other lazy expert of this process has."""
        return self._owner

    @property
    def manifest(self) -> Manifest:
        return self._manifest

    @property
    def store(self) -> ExpertStore:
        return self._store

    @property
    def size(self) -> int:
        return self._size

    def invoke(self, *inputs: Any) -> Any:
        return self.store.acquire(self).invoke(*inputs)

    def invoke_batch(self, *columns: list[Any]) -> list[Any]:
        """Invoke on columns of inputs, in one call if the implementation can."""
        expert = self.store.acquire(self)
        batch = getattr(expert, "invoke_batch", None)
        if batch is not None:
            return list(batch(*columns))
        return [expert.invoke(*row) for row in zip(*columns, strict=True)]


def route_experts(route: Plan) -> Iterator[LazyExpert]:
    """The lazy experts a route may invoke, including declared dependencies."""
    pending = [route]
    while pending:
        node = pending.pop()
        if isinstance(node, Apply):
            if isinstance(node.module, LazyExpert):
                experts = [node.module]
                seen: set[int] = set()
                while experts:
                    expert = experts.pop()
                    if id(expert) in seen:
                        continue
                    seen.add(id(expert))
                    yield expert
                    experts.extend(reversed(expert.dependencies))
            pending.extend(reversed(node.slots))
            pending.extend(reversed(node.args))
        elif isinstance(node, Map):
            pending.append(node.body)
            pending.append(node.source)
