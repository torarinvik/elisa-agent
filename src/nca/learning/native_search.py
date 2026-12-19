"""Native composition search: witness search and bottom-up enumeration in Elisa.

Both run over pure experts whose native libraries step them, on examples packed as the bytes
those libraries read; two values agree when their bytes are equal. The enumeration takes
experts without slots; the witness search also takes experts with slots. Types are
indices into a caller's type universe, and a route names an expert, its binding in that
universe and then its inputs' routes, as the kernels write it. A library object sets up
experts, rules and patterns once and searches many targets in one call.
"""

from array import array
from collections.abc import Callable, Iterator, Sequence
from itertools import accumulate, product
from operator import index
from pathlib import Path
from typing import Any

from nca import native
from nca.abi import Binding, Contract, Module, Term, TypeId, Var, parse_type
from nca.learning.witness import Specification
from nca.planner import Apply, Given, Plan

_CONSTANT, _APPLIED, _DECOMPOSED = 0, 1, 2


def _tokens(term: Term, constructors: dict[tuple[str, int], int], variables: Sequence[str]) -> list[int]:
    """A type term in prefix form: constructor identifiers, and ``-1 - k`` for variable k."""
    if isinstance(term, Var):
        return [-1 - variables.index(term.name)]
    code = constructors.setdefault((term.name, len(term.args)), len(constructors))
    return [code, *(token for argument in term.args for token in _tokens(argument, constructors, variables))]


def _packed(parts: Sequence[bytes]) -> tuple[bytes, array]:
    return b"".join(parts), array("q", accumulate(map(len, parts)))


class _Experts:
    """Pure experts, their libraries, a type universe, each expert's variable, input and slot
    counts, and the patterns of those without slots over the universe."""

    def __init__(self, modules: Sequence[Module], libraries: Sequence[Path], types: Sequence[TypeId],
                 costs: Sequence[int]) -> None:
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
        self.names = [tuple(sorted(module.manifest.contract.variables)) for module in modules]
        constructors: dict[tuple[str, int], int] = {}
        kinds = [_tokens(parse_type(typ), constructors, ()) for typ in self.universe]
        columns: list[int] = []
        pattern_ends: list[int] = []
        for index, (module, cost) in enumerate(zip(modules, costs, strict=True)):
            pattern = module.manifest.contract
            if pattern.slots:
                continue
            columns += [index, cost, len(self.names[index]), len(pattern.inputs)]
            for typ in (*pattern.inputs, pattern.output):
                term = _tokens(parse_type(typ), constructors, self.names[index])
                columns += [len(term), *term]
            pattern_ends.append(len(columns))
        self.shapes = array("q", (count for module, names in zip(modules, self.names, strict=True) for count in
                                  (len(names), len(module.manifest.contract.inputs), len(module.manifest.contract.slots))))
        paths = [native.library_path(library) for library in libraries]
        self.paths = _packed(paths)
        self.tables = (array("q", columns), array("q", pattern_ends),
                       array("q", (arity for (_, arity), _ in sorted(constructors.items(), key=lambda item: item[1]))),
                       array("q", (token for kind in kinds for token in kind)), array("q", accumulate(map(len, kinds))))

    def index(self, typ: TypeId) -> int:
        if typ not in self.universe:
            raise ValueError(f"type {typ!r} is not in the universe")
        return self.universe.index(typ)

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


def _searched(call: Callable[[array, array], int], targets: int, room: int | None) -> tuple[array, array]:
    """Routes and their ends from a kernel call, offering more room while it asks for it."""
    route_ends = array("q", [0]) * targets
    room = 16 * targets if room is None else room
    if room < 0:
        raise ValueError("room must be non-negative")
    while True:
        routes = array("q", [0]) * room
        written = call(routes, route_ends)
        if written >= 0:
            return routes[:written], route_ends
        room = -2 - written


def _route_output(kernel: Any, operation: str, arguments: tuple[Any, ...], targets: int,
                  room: int | None, *counters: array) -> tuple[array, array]:
    room = 16 * targets if room is None else index(room)
    if room < 0:
        raise ValueError("room must be non-negative")
    owned = getattr(kernel, operation + "_packed", None)
    if owned is None:
        bounded = getattr(kernel, operation)
        return _searched(lambda routes, ends: bounded(*arguments, routes, ends, *counters), targets, room)
    ends = array("q", [0]) * targets
    routes = array("q")
    routes.frombytes(owned(*arguments, room, ends, *counters))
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
        self.experts = _Experts(modules, libraries, types,
                                [1 if expert_cost is None else expert_cost(module) for module in modules])
        self.contract = contract
        self._scope = array("q", map(self.experts.index, contract.inputs))
        self._target = self.experts.index(contract.output)
        self._words_per_node = 1 + max(map(len, self.experts.names), default=0)

    def search(self, values: bytes, value_ends: array, target_ends: array, *, max_size: int, max_work: int,
               value_room: int, room: int | None = None) -> tuple[array, array, array]:
        """Every target's search, packed: route entries, where each target's route ends (empty
        where none was found or its work ran out) and five counters a target: work,
        candidates, evaluations, kept routes and whether the work ran out.

        Each example is its input values and then its label, one value ending at each of
        ``value_ends``; target t's examples end at example ``target_ends[t]``. ``room`` is the
        route entries first offered (16 a target unless given).
        """
        if any(type(n) is not int or n < 1 for n in (max_size, max_work, value_room)):
            raise ValueError("budgets must be positive integers")
        counters = array("q", [0]) * (5 * len(target_ends))
        arguments = (*self.experts.paths, *self.experts.tables, self._scope, self._target,
                     values, value_ends, target_ends, max_size, max_work, value_room)
        targets = len(target_ends)
        room = 16 * targets if room is None else index(room)
        # Each given costs one and each application costs at least one plus
        # its children's costs. Each node writes one word and its bindings.
        capacity = targets * max_size * self._words_per_node
        kernel = self.experts.kernel
        if capacity <= room:
            ends = array("q", [0]) * targets
            routes = array("q", [0]) * capacity
            written = kernel.enumerate_routes(*arguments, routes, ends, counters)
            if not 0 <= written <= capacity:
                raise RuntimeError("native enumeration exceeded the route size bound")
            return routes[:written], ends, counters
        routes, route_ends = _route_output(kernel, "enumerate_routes", arguments, targets, room, counters)
        return routes, route_ends, counters

    def plan(self, route: Sequence[int]) -> Plan:
        return self.experts.plan(route, self.contract.inputs)


def _constant_rules(modules: Sequence[Module], goal: TypeId) -> list[tuple[int, TypeId, int, Contract, Binding]]:
    """The experts without inputs or slots that produce ``goal``, in module order."""
    rules = []
    for index, module in enumerate(modules):
        pattern = module.manifest.contract
        binding = pattern.producing(goal)
        if not pattern.inputs and not pattern.slots and binding is not None and \
                frozenset(name for name, _ in binding) == pattern.variables:
            rules.append((index, goal, _CONSTANT, pattern.instance(binding), binding))
    return rules


def _ground_rules(modules: Sequence[Module], universe: tuple[TypeId, ...]) -> list[tuple[int, TypeId, int, Contract, Binding]]:
    """Every ground rule `propose` may try, grouped by output type and phase in its order."""
    rules = []
    for goal in universe:
        rules += _constant_rules(modules, goal)
        for phase in (_APPLIED, _DECOMPOSED):
            for index, module in enumerate(modules):
                pattern = module.manifest.contract
                if (phase == _APPLIED and (not pattern.inputs or pattern.slots)) or \
                        (phase == _DECOMPOSED and module.manifest.witness is None):
                    continue
                matched = pattern.producing(goal)
                if matched is None or any(value not in universe for _, value in matched):
                    continue
                free = tuple(sorted(pattern.variables - dict(matched).keys()))
                for values in product(universe, repeat=len(free)):
                    binding = tuple(sorted((*matched, *zip(free, values, strict=True))))
                    rules.append((index, goal, phase, pattern.instance(binding), binding))
    return rules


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
        self.experts = _Experts(modules, libraries, types, [1] * len(modules))
        self.contract = contract
        universe = self.experts.universe
        extra: dict[TypeId, int] = {}
        def type_id(typ: TypeId) -> int:
            return universe.index(typ) if typ in universe else extra.setdefault(typ, len(universe) + len(extra))
        rules = _ground_rules(modules, universe)
        named = {typ for _, _, _, instance, _ in rules
                 for typ in (*instance.inputs, *(kind for inputs, output in instance.slots for kind in (*inputs, output)))}
        rules += [rule for typ in sorted(named - set(universe)) for rule in _constant_rules(modules, typ)]
        columns: list[int] = []
        record_ends: list[int] = []
        for index, goal, phase, instance, binding in rules:
            if any(value not in universe for _, value in binding):
                raise ValueError(f"rule of {modules[index].manifest.ref} binds a type outside the universe")
            columns += [index, type_id(goal), phase, len(binding), *(universe.index(value) for _, value in binding),
                        len(instance.inputs), *map(type_id, instance.inputs), len(instance.slots)]
            for inputs, output in instance.slots:
                columns += [len(inputs), *map(type_id, inputs), type_id(output)]
            record_ends.append(len(columns))
        self._fixed = (*self.experts.paths, self.experts.shapes, array("q", columns), array("q", record_ends),
                       *self.experts.tables, fallback_size, fallback_work, value_room, hints, array("q", map(self.experts.index, contract.inputs)),
                       self.experts.index(contract.output))

    def search(self, values: bytes, value_ends: array, target_ends: array, *, depth: int,
               expansions: int, room: int | None = None, oracle: Path | None = None,
               query_limit: int = 0) -> tuple[array, array]:
        """Every target's route, packed: entries and where each target's ends (empty: none found).

        Each example is its input values and then its answer, one value ending at each of
        ``value_ends``; target t's examples end at example ``target_ends[t]``. ``room`` is the
        route entries first offered (16 a target unless given). ``oracle`` and ``query_limit``
        are as in `fit`.
        """
        if type(query_limit) is not int or query_limit < 0:
            raise ValueError("the query limit is a non-negative integer")
        arguments = (*self._fixed, values, value_ends, target_ends, depth, expansions,
                     b"" if oracle is None else native.library_path(oracle), query_limit)
        return _route_output(self.experts.kernel, "search_witnesses", arguments, len(target_ends), room)

    def fit(self, values: bytes, value_ends: array, target_ends: array, *, max_depth: int, max_expansions: int,
            max_work: int, room: int | None = None, oracle: Path | None = None,
            query_limit: int = 0) -> tuple[array, array, array]:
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
        counters = array("q", [0]) * (2 * len(target_ends))
        fixed = (*self._fixed[:11], *self._fixed[12:])
        arguments = (*fixed, values, value_ends, target_ends, max_depth, max_expansions, max_work,
                     max(1, self._fixed[11]), b"" if oracle is None else native.library_path(oracle), query_limit)
        routes, route_ends = _route_output(self.experts.kernel, "fit_witnesses", arguments, len(target_ends), room, counters)
        return routes, route_ends, counters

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
