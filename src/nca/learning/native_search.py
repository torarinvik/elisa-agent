"""Native composition search: witness search and bottom-up enumeration in Elisa.

Both run over pure experts whose native libraries step them, on examples packed as the bytes
those libraries read; two values agree when their bytes are equal. The enumeration takes
experts without slots; the witness search also takes experts with slots. Types are
indices into a caller's type universe, and a route names an expert, its binding in that
universe and then its inputs' routes, as the kernels write it. A library object reads the
experts' contracts into rules and patterns once, natively, and searches many targets in one call.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Iterator, Sequence
from itertools import accumulate
from operator import index
from pathlib import Path
from typing import Any

from nca import native
from nca.abi import Contract, Module, TypeId
from nca.learning.witness import Specification
from nca.planner import Apply, Given, Plan
from nca.planner.route_planner import contract_text


def _packed(parts: Sequence[bytes]) -> tuple[bytes, array[int]]:
    return b"".join(parts), array("q", accumulate(map(len, parts)))


class _Experts:
    """Pure experts and the native space of what they can be composed into for a contract over a type universe."""

    def __init__(self, modules: Sequence[Module], libraries: Sequence[Path], contract: Contract, types: Sequence[TypeId],
                 costs: Sequence[int], ruled: bool) -> None:
        kernel = native.load("episodes")
        if kernel is None:
            raise RuntimeError("missing episodes extension")
        self.kernel = kernel
        if len(libraries) != len(modules):
            raise ValueError("one library per module is required")
        if any(module.manifest.effects != frozenset() for module in modules):
            raise ValueError("native search takes pure experts")
        if any(type(cost) is not int or cost < 1 for cost in costs):
            raise ValueError("expert search costs must be positive integers")
        self.modules, self.costs = tuple(modules), tuple(costs)
        self.universe = tuple(dict.fromkeys(types))
        self.names = [sorted(module.manifest.contract.variables) for module in modules]
        blamed = array("q", [-1])
        try:
            self.space = kernel.composition_space(
                "\n".join([contract_text(module.manifest.contract) for module in modules]).encode(), array("q", costs),
                bytes([module.manifest.witness is not None for module in modules]), "\n".join(self.universe).encode(),
                contract_text(contract).encode(), ruled, *_packed([native.library_path(library) for library in libraries]), blamed)
        except kernel.CompositionError as error:
            if error.variant == "Unlisted":
                missing = next(typ for typ in (*contract.inputs, contract.output) if typ not in self.universe)
                raise ValueError(f"type {missing!r} is not in the universe") from None
            if error.variant == "Unbound":
                raise ValueError(f"rule of {modules[blamed[0]].manifest.ref} binds a type outside the universe") from None
            raise ValueError(f"no space of routes: {error}") from None

    def plan(self, route: Sequence[int], inputs: Sequence[TypeId]) -> Plan:
        """The plan a route written by the kernels stands for, over a scope of ``inputs``."""
        entries = iter(route)
        def decoded(scope: Sequence[TypeId]) -> Plan:
            entry = next(entries)
            if entry < 0:
                return Given(scope[-1 - entry], -1 - entry)
            binding = tuple((name, self.universe[next(entries)]) for name in self.names[entry])
            instance = self.modules[entry].manifest.contract.instance(binding)
            arguments = tuple(decoded(scope) for _ in instance.inputs)
            return Apply(self.modules[entry], arguments, tuple(decoded(slot) for slot, _ in instance.slots), binding)
        return decoded(inputs)


def _routes(search: Callable[[int, array[int]], bytes], targets: int, room: int | None) -> tuple[array[int], array[int]]:
    """Routes and their ends from a kernel call that first makes room for ``room`` of their entries."""
    room = 16 * targets if room is None else index(room)
    if room < 0:
        raise ValueError("room must be non-negative")
    routes, ends = array("q"), array("q", bytes(8 * targets))
    routes.frombytes(search(room, ends))
    return routes, ends


class NativeEnumeration:
    """Bottom-up enumeration as `fit` in nca-structural-experts runs it, in Elisa.

    An answer longer than ``value_room`` bytes is a failure. There is no execution budget
    beyond one step per application, no codebook, no required positions and no trace; work,
    candidates, evaluations and kept routes are counted as `fit` counts them.
    """

    def __init__(self, modules: Sequence[Module], libraries: Sequence[Path], contract: Contract, *,
                 types: Sequence[TypeId], expert_cost: Callable[[Module], int] | None = None) -> None:
        if contract.slots or contract.variables:
            raise ValueError("a ground slot-free contract is required")
        if any(module.manifest.contract.slots for module in modules):
            raise ValueError("the native enumeration takes experts without slots")
        self.experts = _Experts(modules, libraries, contract, types,
                                [1 if expert_cost is None else expert_cost(module) for module in modules], False)
        self.contract = contract

    def search(self, values: bytes, value_ends: array[int], target_ends: array[int], *, max_size: int, max_work: int,
               value_room: int, room: int | None = None) -> tuple[array[int], array[int], array[int]]:
        """Every target's search, packed: route entries, where each target's route ends (empty
        where none was found or its work ran out) and five counters a target: work,
        candidates, evaluations, kept routes and whether the work ran out.

        Each example is its input values and then its label, one value ending at each of
        ``value_ends``; target t's examples end at example ``target_ends[t]``. ``room`` is the
        route entries first offered (16 a target unless given).
        """
        if any(type(n) is not int or n < 1 for n in (max_size, max_work, value_room)):
            raise ValueError("budgets must be positive integers")
        counters = array("q", bytes(40 * len(target_ends)))
        routes, ends = _routes(lambda room, ends: self.experts.kernel.enumerate_routes(
            self.experts.space, values, value_ends, target_ends, max_size, max_work, value_room, room, ends, counters),
            len(target_ends), room)
        return routes, ends, counters

    def plan(self, route: Sequence[int]) -> Plan:
        return self.experts.plan(route, self.contract.inputs)


class NativeWitnessLibrary:
    """`propose`'s search, without queries, in Elisa, set up once for many targets.

    The contract of module ``i`` determines which step ``libraries[i]`` must export.
    Experts with slots require ``nca_step_v3``. Slot-free experts use ``nca_step_v2`` or
    the unary ``nca_step_v1``. Search rejects a missing compatible step before execution.
    Goal decomposition uses ``nca_witness_v1`` or ``nca_witness_next_v1``. An expert
    with one slot can decompose goals through ``nca_slot_witness_v1`` and a hint. With
    ``hints``, every decomposed rule is also tried with each hint of its inputs: scope inputs of
    their types, then constant rules' values, as `fit_witness` in nca-structural-experts offers
    them, but uncharged. Each search has its own memo and expansions and no execution budget
    beyond one step an application; an answer longer than ``value_room`` bytes is a failure,
    and a slot is answered with full confidence. With ``fallback_size``, a goal
    no rule solves, without the expansions running out, falls back on `NativeEnumeration`'s
    search up to that size, spending at most ``fallback_work``, as `propose` does with a
    `fit` fallback that gives up when its work runs out.
    """

    def __init__(self, modules: Sequence[Module], libraries: Sequence[Path], contract: Contract, *,
                 types: Sequence[TypeId], fallback_size: int = 0, fallback_work: int = 1,
                 value_room: int = 1 << 16, hints: bool = False) -> None:
        if contract.slots:
            raise ValueError("a contract without slots is required")
        if fallback_size and any(module.manifest.contract.slots for module in modules):
            raise ValueError("the native enumeration fallback takes experts without slots")
        if any(type(n) is not int or n < 0 for n in (fallback_size, fallback_work, value_room)) or \
                (fallback_size and (fallback_work < 1 or value_room < 1)):
            raise ValueError("fallback limits must be non-negative integers, positive when used")
        self.experts = _Experts(modules, libraries, contract, types, [1] * len(modules), True)
        self.contract = contract
        self._settings = (fallback_size, fallback_work, value_room, hints)

    def search(self, values: bytes, value_ends: array[int], target_ends: array[int], *, depth: int,
               expansions: int, room: int | None = None, oracle: Path | None = None,
               query_limit: int = 0) -> tuple[array[int], array[int]]:
        """Every target's route, packed: entries and where each target's ends (empty: none found).

        Each example is its input values and then its answer, one value ending at each of
        ``value_ends``; target t's examples end at example ``target_ends[t]``. ``room`` is the
        route entries first offered (16 a target unless given). ``oracle`` and ``query_limit``
        are as in `fit`.
        """
        if type(query_limit) is not int or query_limit < 0:
            raise ValueError("the query limit is a non-negative integer")
        asked = b"" if oracle is None else native.library_path(oracle)
        return _routes(lambda room, ends: self.experts.kernel.search_witnesses(
            self.experts.space, values, value_ends, target_ends, *self._settings, depth, expansions, asked, query_limit,
            room, ends), len(target_ends), room)

    def fit(self, values: bytes, value_ends: array[int], target_ends: array[int], *, max_depth: int, max_expansions: int,
            max_work: int, room: int | None = None, oracle: Path | None = None,
            query_limit: int = 0) -> tuple[array[int], array[int], array[int]]:
        """`search` by deepening rounds, as `fit_witness` in nca-structural-experts runs them.

        Round r searches to depth ``min(max_depth, r + 2)`` with ``fallback_work * 4**r``
        expansions; the fallback's cap starts at ``fallback_work``, doubles each round until
        ``max_depth`` and grows fourfold after. A target's expansions, hint values, and fallback
        work all spend one limit, ``max_work``; hints are computed once for each scope and a
        failed fallback is not repeated with no more work. Unlike `fit_witness`, a witness's
        progress and checking a route on an example cost nothing: native witnesses report no
        progress. Also returns each target's work and expansions spent, in pairs.

        ``oracle`` is a library exporting ``nca_oracle_v1``, which answers a query witness's
        questions about each target's own goal, at most ``query_limit`` answers a target, as a
        fresh ``QuerySession`` with that limit does.
        """
        if any(type(n) is not int or n < 1 for n in (max_depth, max_expansions, max_work)):
            raise ValueError("limits must be positive integers")
        if type(query_limit) is not int or query_limit < 0:
            raise ValueError("the query limit is a non-negative integer")
        counters = array("q", bytes(16 * len(target_ends)))
        asked = b"" if oracle is None else native.library_path(oracle)
        routes, ends = _routes(lambda room, ends: self.experts.kernel.fit_witnesses(
            self.experts.space, values, value_ends, target_ends, *self._settings, max_depth, max_expansions, max_work, asked,
            query_limit, room, ends, counters), len(target_ends), room)
        return routes, ends, counters

    def plan(self, route: Sequence[int]) -> Plan:
        return self.experts.plan(route, self.contract.inputs)


def propose_native(modules: Sequence[Module], libraries: Sequence[Path], target: Specification, *,
                   types: Sequence[TypeId], depth: int, expansions: int,
                   encode: Callable[[TypeId, Any], bytes], fallback_size: int = 0, fallback_work: int = 1,
                   hints: bool = False, oracle: Path | None = None, query_limit: int = 0) -> Plan | None:
    """`propose` in one native call; ``encode`` gives a value's bytes as the libraries read them, and
    ``oracle`` answers query witnesses as a ``QuerySession`` of ``query_limit`` labels does."""
    return propose_many_native(modules, libraries, [target], types=types, depth=depth, expansions=expansions,
                               encode=encode, fallback_size=fallback_size, fallback_work=fallback_work,
                               hints=hints, oracle=oracle, query_limit=query_limit)[0]


def propose_many_native(modules: Sequence[Module], libraries: Sequence[Path], targets: Sequence[Specification], *,
                        types: Sequence[TypeId], depth: int, expansions: int,
                        encode: Callable[[TypeId, Any], bytes], fallback_size: int = 0,
                        fallback_work: int = 1, hints: bool = False, oracle: Path | None = None,
                        query_limit: int = 0) -> list[Plan | None]:
    """`propose` for targets sharing one contract, in one native call (see `NativeWitnessLibrary`)."""
    if not targets or any(target.contract != targets[0].contract or target.required or not target.examples
                          for target in targets):
        raise ValueError("targets need one contract, examples and no required inputs")
    library = NativeWitnessLibrary(modules, libraries, targets[0].contract, types=types,
                                   fallback_size=fallback_size, fallback_work=fallback_work, hints=hints)
    ports = (*library.contract.inputs, library.contract.output)
    values, value_ends = _packed([encode(typ, value) for target in targets for example in target.examples
                                  for typ, value in zip(ports, (*example.inputs, example.output), strict=True)])
    routes, route_ends = library.search(values, value_ends, array("q", accumulate(len(t.examples) for t in targets)),
                                        depth=depth, expansions=expansions, oracle=oracle,
                                        query_limit=query_limit)
    starts: Iterator[int] = iter((0, *route_ends[:-1]))
    return [library.plan(routes[start:end]) if end > start else None
            for start, end in zip(starts, route_ends, strict=True)]
