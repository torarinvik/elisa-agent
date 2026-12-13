"""Many shallow requests over one library, answered in Elisa by forward grounding (THEORY §2.19).

For each request Elisa grounds the declarations scope by scope, installs the scoped graph,
expands input positions where a scope supplies a type an instance takes twice, and finds the
first declaration-order witness at the first feasible depth, as `GroundPlanner.shallow` does
for one request. The plans come back encoded; Python builds a plan's terms only when it is
read.
"""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from types import ModuleType
from typing import overload

from nca.abi import Binding, Module, TypeId
from nca.planner.ground import DEFAULT_EXPANSION_BYTES, DEFAULT_FRONTIER_BYTES
from nca.planner.scoped import _Library, _library
from nca.planner.specialize import DEFAULT_SPECIALIZATION_BYTES, _decode
from nca.planner.terms import Apply, Given, Map, Plan

# The kernel's request statuses after 0 (answered): its PlanningError variants, in order.
_FAILURES = ("invalid graph", "invalid workspace", "invalid cost", "resource limit",
             "requires scope")
_RESOURCE_LIMIT = 4


class ScopedPlans(Sequence[Plan | None]):
    """Each request's first shallow witness, or None where it has none, decoded when read.

    Reading a request whose search ran out of its budgets raises `MemoryError`, as
    `GroundPlanner.shallow` does; any other failure raises `ValueError`."""

    def __init__(self, library: _Library, words: array[int], ends: array[int],
                 statuses: array[int]) -> None:
        self._library = library
        self._words, self._ends, self.statuses = words, ends, statuses
        self._types: dict[tuple[int, int], TypeId] = {}

    def __len__(self) -> int:
        return len(self.statuses)

    @overload
    def __getitem__(self, index: int) -> Plan | None: ...

    @overload
    def __getitem__(self, index: slice) -> Sequence[Plan | None]: ...

    def __getitem__(self, index: int | slice) -> Plan | None | Sequence[Plan | None]:
        if isinstance(index, slice):
            return [self[item] for item in range(*index.indices(len(self)))]
        if index < 0:
            index += len(self)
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
        catalog, words, bound = self._library.program_catalog, self._words, []
        for name in self._library.program.names[rule]:
            end = start + 1 + words[start]
            bound.append((name, _decode(catalog, words, start + 1, end)))
            start = end
        return tuple(sorted(bound))

    def _decoded(self, start: int, stop: int) -> Plan:
        words, built, cursor = self._words, [], start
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
                children = tuple(built[node] for node in
                                 words[cursor + 3:cursor + 3 + slots + arguments])
                record = cursor + 3 + slots + arguments
                built.append(Apply(modules[head], children[slots:], children[:slots],
                                   self._binding(head, record + 1)))
                cursor = record + 1 + words[record]
        return built[words[stop - 1]]


def scoped_shallow(kernel: ModuleType, modules: Sequence[Module],
                   requests: Sequence[tuple[Sequence[TypeId], TypeId]], *, fuel: int,
                   specialization_fuel: int,
                   max_specialization_bytes: int = DEFAULT_SPECIALIZATION_BYTES,
                   max_expansion_bytes: int = DEFAULT_EXPANSION_BYTES,
                   max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> ScopedPlans:
    """The first declaration-order witness of each `(available, goal)` request at the first
    feasible depth up to `fuel`, with scopes grounded to `specialization_fuel`.

    Each request has the budgets `GroundPlanner` gives one: the grounding words share
    `max_specialization_bytes` (three arrays of eight-byte words) and each graph column holds
    at most that many bytes; the position graph holds at most `max_expansion_bytes`; the
    decision table at most `max_workspace_bytes`."""
    if fuel < 0 or specialization_fuel < 0:
        raise ValueError("fuel must be nonnegative")
    if fuel > specialization_fuel:
        # Scopes grounded to a depth hold every witness up to that depth and no deeper.
        raise ValueError("fuel exceeds specialization_fuel")
    library = _library(modules)
    program = library.program
    givens, given_ends, goals, goal_ends = array("q"), array("q"), array("q"), array("q")
    for available, goal in requests:
        givens.extend(library.words(available))
        given_ends.append(len(givens))
        goals.extend(library.words((goal,)))
        goal_ends.append(len(goals))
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
    return ScopedPlans(library, words, ends, statuses)
