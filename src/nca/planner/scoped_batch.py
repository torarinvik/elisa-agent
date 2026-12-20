"""Many shallow requests over one library, answered in Elisa by forward grounding (THEORY §2.19).

For each request Elisa grounds the declarations scope by scope, installs the scoped graph,
expands input positions where a scope supplies a type an instance takes twice, and finds the
first declaration-order witness at the first feasible depth, as `GroundPlanner.shallow` does
for one request. The plans come back encoded; Python builds a plan's terms only when it is
read.
"""

from __future__ import annotations

from array import array
from collections.abc import Iterator, Sequence
from types import ModuleType
from typing import overload

from nca import native
from nca.abi import Binding, Module, TypeId
from nca.planner.ground import DEFAULT_EXPANSION_BYTES, DEFAULT_FRONTIER_BYTES
from nca.planner.scoped import _Library, _library
from nca.planner.specialize import DEFAULT_SPECIALIZATION_BYTES, _decode
from nca.planner.terms import Apply, Given, Map, Plan

# The kernel's request statuses after 0 (answered): its PlanningError variants, in order.
_FAILURES = ("invalid graph", "invalid workspace", "invalid cost", "resource limit",
             "requires scope", "unsupported")
_RESOURCE_LIMIT = 4
_UNSUPPORTED = 6


class ScopedPlans(Sequence[Plan | None]):
    """Each request's first shallow witness, or None where it has none, decoded when read.

    Reading a request whose search ran out of its budgets raises `MemoryError`, as
    `GroundPlanner.shallow` does; any other failure raises `ValueError`."""

    def __init__(self, kernel: ModuleType, library: _Library, givens: array[int], given_ends: array[int],
                 words: array[int], ends: array[int], statuses: array[int]) -> None:
        self._kernel, self._library = kernel, library
        self._givens, self._given_ends = givens, given_ends
        self._words, self._ends, self.statuses = words, ends, statuses
        self._types: dict[tuple[int, int], TypeId] = {}

    @property
    def modules(self) -> tuple[Module, ...]:
        """The library the requests were planned over; a plan's rule indexes it."""
        return self._library.modules

    def slotted(self, calls: Sequence[int]) -> tuple[array[int], array[int], array[int]]:
        """Each plan compiled in Elisa into a program of the slotted runner (THEORY §20.27).

        `calls[rule]` is the runner's call for each module, or -1 for one it cannot call.
        Gives the programs' words, where each one ends, and each request's status: a
        request without a plan has no words and keeps its status, and a plan with a map or
        a module without a call has the status `unsupported`."""
        if len(calls) != len(self._library.modules):
            raise ValueError("calls must name one call or -1 for each module")
        library, count = self._library, len(self.statuses)
        programs = array("q", [0]) * max(64, 2 * len(self._words))
        ends, statuses = array("q", [0]) * count, array("q", [0]) * count
        rules = array("q", calls)
        first = 0
        while first < count:
            first = self._kernel.scoped_slotted(
                library.arities, *library.slots, rules, self._givens, self._given_ends,
                self._words, self._ends, self.statuses, first, programs, ends, statuses)
            if first < count:
                programs.extend(array("q", [0]) * len(programs))
        del programs[ends[count - 1] if count else 0:]
        return programs, ends, statuses

    def __len__(self) -> int:
        return len(self.statuses)

    def __iter__(self) -> Iterator[Plan | None]:
        # Node indices are local to each plan. Equal words in this library
        # encode identical bindings, input positions and immutable plan trees.
        decoded: dict[bytes, Plan] = {}
        words = memoryview(self._words)
        start = 0
        for index, stop in enumerate(self._ends):
            if self.statuses[index] or start == stop:
                yield self[index]
            else:
                key = bytes(words[start:stop])
                plan = decoded.get(key)
                if plan is None:
                    plan = self._decoded(start, stop)
                    decoded[key] = plan
                yield plan
            start = stop

    @overload
    def __getitem__(self, index: int) -> Plan | None: ...

    @overload
    def __getitem__(self, index: slice) -> Sequence[Plan | None]: ...

    def __getitem__(self, index: int | slice) -> Plan | None | Sequence[Plan | None]:
        if isinstance(index, slice):
            return [self[item] for item in range(*index.indices(len(self)))]
        if index < 0:
            index = range(len(self))[index]
        status = self.statuses[index]
        if status == _RESOURCE_LIMIT:
            raise MemoryError(f"request {index} exceeds its grounding, expansion or decision budget")
        if status:
            raise ValueError(f"request {index}: {_FAILURES[status - 1]}")
        start, stop = self._ends[index - 1] if index else 0, self._ends[index]
        return self._decoded(start, stop) if stop > start else None

    def _type(self, start: int) -> tuple[TypeId, int]:
        """The type whose word count is at `start`, and where the words after it end."""
        stop = start + 1 + self._words[start]
        name = self._types.get((start, stop))
        if name is None:
            name = _decode(self._library.program_catalog, self._words, start + 1, stop)
            self._types[(start, stop)] = name
        return name, stop

    def _binding(self, rule: int, start: int) -> Binding:
        """The binding a grounded record after its rule spells from `start`."""
        names = self._library.program.names[rule]
        if not names:
            return ()
        catalog, words = self._library.program_catalog, self._words
        if len(names) == 1:
            return ((names[0], _decode(catalog, words, start + 1, start + 1 + words[start])),)
        bound = []
        for name in names:
            end = start + 1 + words[start]
            bound.append((name, _decode(catalog, words, start + 1, end)))
            start = end
        return tuple(sorted(bound))

    def _decoded(self, start: int, stop: int) -> Plan:
        words, cursor = self._words, start
        built: list[Plan] = []
        modules = self._library.modules
        while cursor < stop - 1:
            head = words[cursor]
            if head == -1:
                position = words[cursor + 1]
                name, cursor = self._type(cursor + 2)
                built.append(Given(name, None if position < 0 else position))
            elif head == -2:
                body, source = built[words[cursor + 1]], built[words[cursor + 2]]
                name, cursor = self._type(cursor + 3)
                built.append(Map(name, body, source))
            else:
                slots, arguments = words[cursor + 1], words[cursor + 2]
                record = cursor + 3 + slots + arguments
                children = tuple(map(built.__getitem__, words[cursor + 3:record]))
                built.append(Apply(modules[head], children[slots:], children[:slots],
                                   self._binding(head, record + 1)))
                cursor = record + 1 + words[record]
        return built[words[stop - 1]]


class ScopedRequests:
    """`(available, goal)` requests packed once for a library, to plan again without packing."""

    def __init__(self, modules: Sequence[Module], requests: Sequence[tuple[Sequence[TypeId], TypeId]]) -> None:
        library = self._library = _library(modules)
        self.givens, self.given_ends, self.goals, self.goal_ends = array("q"), array("q"), array("q"), array("q")
        for available, goal in requests:
            self.givens.extend(library.words(available))
            self.given_ends.append(len(self.givens))
            self.goals.extend(library.words((goal,)))
            self.goal_ends.append(len(self.goals))

    def __len__(self) -> int:
        return len(self.given_ends)


def plan_batch(modules: Sequence[Module],
               requests: Sequence[tuple[Sequence[TypeId], TypeId]] | ScopedRequests, *,
               fuel: int = 8, specialization_fuel: int | None = None,
               max_specialization_bytes: int = DEFAULT_SPECIALIZATION_BYTES,
               max_expansion_bytes: int = DEFAULT_EXPANSION_BYTES,
               max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> ScopedPlans:
    """Find shallow witnesses for ground requests over an input-determined library.

    Pass ScopedRequests to reuse an encoding while the declarations stay fixed.
    Read individual results to decode them or pass the packed batch to the slotted runner.
    """
    kernel = native.load("planning")
    if kernel is None:
        raise RuntimeError("batch planning requires the native planning extension")
    return scoped_shallow(kernel, modules, requests, fuel=fuel,
                          specialization_fuel=fuel if specialization_fuel is None else specialization_fuel,
                          max_specialization_bytes=max_specialization_bytes,
                          max_expansion_bytes=max_expansion_bytes, max_workspace_bytes=max_workspace_bytes)


def scoped_shallow(kernel: ModuleType, modules: Sequence[Module],
                   requests: Sequence[tuple[Sequence[TypeId], TypeId]] | ScopedRequests, *, fuel: int,
                   specialization_fuel: int,
                   max_specialization_bytes: int = DEFAULT_SPECIALIZATION_BYTES,
                   max_expansion_bytes: int = DEFAULT_EXPANSION_BYTES,
                   max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> ScopedPlans:
    """The first declaration-order witness of each `(available, goal)` request at the first
    feasible depth up to `fuel`, with scopes grounded to `specialization_fuel`. Requests
    planned again and again can be packed once as `ScopedRequests`.

    Each request has the budgets `GroundPlanner` gives one: the grounding words share
    `max_specialization_bytes` (three arrays of eight-byte words) and each graph column holds
    at most that many bytes; the position graph holds at most `max_expansion_bytes`; the
    decision table at most `max_workspace_bytes`."""
    if fuel < 0 or specialization_fuel < 0:
        raise ValueError("fuel must be nonnegative")
    if fuel > specialization_fuel:
        # Scopes grounded to a depth hold every witness up to that depth and no deeper.
        raise ValueError("fuel exceeds specialization_fuel")
    if isinstance(requests, ScopedRequests):
        # Constructor IDs belong to the declarations used when packing.
        library = requests._library
        if len(library.modules) != len(modules) or any(
                current is not original or current.manifest is not manifest
                for current, original, manifest in zip(modules, library.modules, library.manifests, strict=True)):
            raise ValueError("the requests were packed for another library or earlier manifests")
    else:
        requests = ScopedRequests(modules, requests)
        library = requests._library
    program = library.program
    givens, given_ends, goals, goal_ends = requests.givens, requests.given_ends, requests.goals, requests.goal_ends
    arities, sequence = library.arities, library.sequence
    count = len(requests)
    ends, statuses = array("q", [0]) * count, array("q", [0]) * count
    words = array("q", [0]) * max(64, 64 * count)
    first = 0
    while first < count:
        first = kernel.scoped_shallow(
            arities, program.tokens, program.ends, *library.slots, sequence, *library.charges(False, False),
            givens, given_ends, goals, goal_ends, max_specialization_bytes // 24,
            max_specialization_bytes // 8, max_expansion_bytes // 65, max_workspace_bytes // 8,
            specialization_fuel, fuel, first, words, ends, statuses)
        if first < count:
            words.extend(array("q", [0]) * len(words))
    del words[ends[count - 1] if count else 0:]
    return ScopedPlans(kernel, library, givens, given_ends, words, ends, statuses)
