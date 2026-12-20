"""Installation boundary for native contract instances."""

from __future__ import annotations

import operator
import sys
from array import array
from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from functools import lru_cache
from itertools import islice
from types import ModuleType

from nca.abi import (
    App, Binding, Calls, Contract, Manifest, Module, Term, TypeId, Var, VarName, canonical_type, elem_type, match_type,
    parse_type, seq_type, type_variables, variables_of,
)

from nca.planner.terms import Apply, Given, Map, Plan

DEFAULT_SPECIALIZATION_BYTES = 64 * 1024 * 1024


@dataclass(frozen=True, slots=True)
class ScopedGrounding:
    """Forward grounding scope by scope is the route (THEORY §2.19): the planner installs it
    with `nca.planner.scoped.install_scopes`."""


@dataclass(frozen=True, slots=True)
class Instance:
    module: Module
    contract: Contract
    generation: int
    binding: Binding = ()


def _types(contract: Contract) -> tuple[TypeId, ...]:
    return (contract.output, *contract.inputs,
            *(t for inputs, target in contract.slots for t in (*inputs, target)))


def _immutable_pattern(contract: Contract) -> bool:
    return (type(contract) is Contract and type(contract.inputs) is tuple and type(contract.slots) is tuple
            and type(contract.output) is str and all(type(t) is str for t in contract.inputs)
            and all(type(slot) is tuple and type(slot[0]) is tuple and type(slot[1]) is str
                    and all(type(t) is str for t in slot[0]) for slot in contract.slots))


def _immutable_charges(manifest: Manifest, expected: bool) -> bool:
    if type(manifest) is not Manifest or type(manifest.cost) not in (float, int):
        return False
    calls = manifest.expected_calls if expected and manifest.expected_calls is not None else manifest.calls
    return type(calls) is tuple and all(
        type(c) is Calls and type(c.fixed) in (int, float) and type(c.per_element) in (int, float)
        for c in calls)


def _contains_sequence(term: Term) -> bool:
    return isinstance(term, App) and ((term.name == "seq" and len(term.args) == 1)
                                     or any(map(_contains_sequence, term.args)))


class UnsupportedContract(ValueError):
    """The declarations need capabilities outside the native planner's current scope."""


@dataclass(frozen=True, slots=True)
class FirstMap:
    """The unique source and the depth through which it suffices."""

    depth: int
    source: TypeId
    priority_sources: tuple[TypeId, ...] | None


@dataclass(frozen=True, slots=True, eq=False)
class _GroundingLibrary:
    contracts: tuple[Contract, ...]
    patterns: tuple[tuple[TypeId, ...], ...]
    free: bool
    polymorphic: bool
    slots: bool
    input_determined: bool
    sequence_output: bool
    polymorphic_source: bool
    sequence_pattern: bool

    def may_need_sources(self, available: Sequence[TypeId], goals: Sequence[TypeId]) -> bool:
        """Can output-directed expansion miss a polymorphic map source?"""
        return self.polymorphic_source and (
            self.sequence_pattern or any(_contains_sequence(parse_type(t)) for t in (*available, *goals)))

    def flat_join(self, available: Sequence[TypeId]) -> bool:
        return (not self.polymorphic and not self.sequence_output
                and all(elem_type(t) is None for t in available))

    def scoped(self, available: Sequence[TypeId], goals: Sequence[TypeId]) -> bool:
        """The input-determined library needs forward grounding in each scope."""
        if not self.input_determined:
            return False
        if self.slots:
            return self.free or self.may_need_sources(available, goals)
        return self.free and not self.polymorphic and not self.flat_join(available)


_recent_grounding_library: _GroundingLibrary | None = None


def _grounding_library(contracts: tuple[Contract, ...]) -> _GroundingLibrary:
    global _recent_grounding_library
    recent = _recent_grounding_library
    if (recent is not None and len(contracts) == len(recent.contracts)
            and all(map(operator.is_, contracts, recent.contracts))):
        return recent
    patterns = tuple(_types(contract) for contract in contracts)
    polymorphic_source = any(c.polymorphic and (
        isinstance(parse_type(c.output), Var) or elem_type(c.output) is not None) for c in contracts)
    library = _GroundingLibrary(
        contracts, patterns,
        free=any(c.free for c in contracts),
        polymorphic=any(c.polymorphic for c in contracts),
        slots=any(c.slots for c in contracts),
        # Every variable in the output or slots must originate in an input.
        input_determined=all(c.variables <= frozenset().union(*(variables_of(t) for t in c.inputs))
                             for c in contracts),
        sequence_output=any(elem_type(c.output) is not None for c in contracts),
        polymorphic_source=polymorphic_source,
        sequence_pattern=polymorphic_source and any(
            _contains_sequence(parse_type(t)) for rule in patterns for t in rule),
    )
    if all(_immutable_pattern(c) for c in contracts):
        _recent_grounding_library = library
    return library


def scoped_fallback(modules: Sequence[Module]) -> bool:
    """Can forward grounding replace a map-source probe that stopped short of the depth?"""
    return _grounding_library(tuple(m.manifest.contract for m in modules)).input_determined


@lru_cache(maxsize=4096)
def _canonical_scope_type(type_id: TypeId) -> bool:
    return canonical_type(type_id) == type_id


def supported_instances(modules: Sequence[Module], available: Sequence[TypeId],
                        goals: Sequence[TypeId]) -> bool:
    """Check installation prerequisites. Forward closure checks reachable map sources."""
    library = _grounding_library(tuple(m.manifest.contract for m in modules))
    if not library.free and not library.may_need_sources(available, goals):
        return True
    if not all(_canonical_scope_type(t) if type(t) is str else canonical_type(t) == t
               for t in (*available, *goals)):
        return False
    # The early return excludes the case with neither free variables nor
    # map sources. Scoped and polymorphic libraries need input determination.
    if library.slots or library.polymorphic:
        return library.input_determined
    # An input-determined library can choose flat or scoped grounding later.
    return library.input_determined or library.flat_join(available)


def _encode_term(constructors: dict[tuple[str, int], int], destination: array[int],
                 term: Term, names: dict[str, int]) -> None:
    if isinstance(term, Var):
        if not isinstance(term.name, str):
            raise ValueError("scoped variable at the installation boundary")
        destination.append(names.setdefault(term.name, -1 - len(names)))
        return
    key = (term.name, len(term.args))
    destination.append(constructors.setdefault(key, len(constructors)))
    for argument in term.args:
        _encode_term(constructors, destination, argument, names)


class _Program:
    def __init__(self) -> None:
        self.constructors: dict[tuple[str, int], int] = {}
        self.tokens = array("q")
        self.ends = array("q")
        self.names: list[tuple[str, ...]] = []

    def encode(self, destination: array[int], term: Term, names: dict[str, int]) -> None:
        _encode_term(self.constructors, destination, term, names)

    def register(self, types: tuple[TypeId, ...], *, forward: bool = False) -> None:
        names: dict[str, int] = {}
        if forward:
            inputs = array("q")
            for t in types[1:]:
                self.encode(inputs, parse_type(t), names)
            self.encode(self.tokens, parse_type(types[0]), names)
            self.tokens.extend(inputs)
        else:
            for t in types:
                self.encode(self.tokens, parse_type(t), names)
        self.names.append(tuple(names))
        self.ends.append(len(self.tokens))


@dataclass(frozen=True, slots=True, eq=False)
class _RegisteredRules:
    """Declaration columns shared by requests with the same ordered patterns."""

    tokens: memoryview
    ends: memoryview
    names: tuple[tuple[str, ...], ...]
    constructors: dict[tuple[str, int], int]
    catalog: tuple[tuple[str, int], ...]
    arities: memoryview
    _known_words: dict[TypeId, array[int]] = field(default_factory=dict)

    def encode_scope_words(self, constructors: dict[tuple[str, int], int],
                           destination: array[int], names: Iterable[TypeId]) -> None:
        for name in names:
            plain = type(name) is str
            words = self._known_words.get(name) if plain else None
            if words is not None:
                destination.extend(words)
                continue
            start = len(destination)
            _encode_term(constructors, destination, parse_type(name), {})
            # Only retain words that refer to declaration constructors. An
            # added constructor is numbered independently in each request.
            if plain and len(constructors) == len(self.catalog) and len(self._known_words) < 256:
                self._known_words[name] = destination[start:]

    def catalog_for(self, constructors: dict[tuple[str, int], int]) -> tuple[tuple[tuple[str, int], ...], memoryview]:
        if len(constructors) == len(self.catalog):
            return self.catalog, self.arities
        catalog = tuple(constructors)
        return catalog, memoryview(array("q", (arity for _, arity in catalog))).toreadonly()


def _register_rules(patterns: tuple[tuple[TypeId, ...], ...], forward: bool) -> _RegisteredRules:
    program = _Program()
    for rule in patterns:
        program.register(rule, forward=forward)
    catalog = tuple(program.constructors)
    arities = array("q", (arity for _, arity in catalog))
    return _RegisteredRules(memoryview(program.tokens).toreadonly(), memoryview(program.ends).toreadonly(),
                            tuple(program.names), program.constructors, catalog, memoryview(arities).toreadonly())


_cached_rules = lru_cache(maxsize=16)(_register_rules)


def _registered_rules(contracts: Sequence[Contract], *, forward: bool = False,
                      map_body: bool = False) -> _RegisteredRules:
    # Flatten current declarations before computing the key. Costs, modules and
    # ground scopes are separate, and request-only constructors never enter the cache.
    patterns = tuple(_types(contract) for contract in contracts)
    return _rules_for_patterns(patterns, forward=forward, map_body=map_body)


def _rules_for_patterns(patterns: tuple[tuple[TypeId, ...], ...], *,
                        forward: bool, map_body: bool) -> _RegisteredRules:
    if map_body:
        patterns += ((seq_type("?element"), "?element"),)
    if all(type(word) is str for rule in patterns for word in rule):
        return _cached_rules(patterns, forward)
    return _register_rules(patterns, forward)


def _decode(constructors: tuple[tuple[str, int], ...], pool: array[int] | memoryview,
            first: int, stop: int) -> TypeId:
    # A single constructor and a unary constructor over a leaf need no stack.
    if stop == first + 1:
        return constructors[pool[first]][0]
    if stop == first + 2:
        return f"{constructors[pool[first]][0]}[{constructors[pool[first + 1]][0]}]"
    stack: list[str] = []
    for token in reversed(pool[first:stop]):
        name, arity = constructors[token]
        if arity:
            name += "[" + ",".join(stack.pop() for _ in range(arity)) + "]"
        stack.append(name)
    return stack[0]


@dataclass(slots=True)
class JoinedGraph:
    """Native graph columns with binding metadata for inspected rules only."""

    modules: tuple[Module, ...]
    names: tuple[tuple[str, ...], ...]
    catalog: tuple[tuple[str, int], ...]
    pool: array[int] | memoryview
    records: array[int] | memoryview
    origins: array[int] | memoryview
    outputs: array[int] | memoryview
    limits: array[int] | memoryview
    inputs: array[int] | memoryview
    prices: array[float] | memoryview
    vertices: int
    goal_vertices: array[int] | None

    @property
    def forward(self) -> bool:
        return self.goal_vertices is not None

    def needs_order(self, available: Sequence[TypeId]) -> bool:
        """Can a later declaration be the first viable producer at some depth?"""
        if self.forward:
            return True
        first: dict[TypeId, Contract] = {}
        for module in self.modules:
            contract = module.manifest.contract
            prior = first.setdefault(contract.output, contract)
            if (prior.inputs and prior.inputs != contract.inputs
                    and contract.output not in available):
                return True
        return False

    def module(self, index: int) -> Module:
        return self.modules[self.records[self.origins[index]]]

    def binding(self, index: int) -> Binding:
        cursor = self.origins[index]
        names = self.names[self.records[cursor]]
        spans = iter(self.records[cursor + 2:cursor + 2 + 2 * len(names)])
        return tuple(sorted((name, _decode(self.catalog, self.pool, next(spans), next(spans)))
                            for name in names))


def _packed_joined_graph(modules: Sequence[Module], rules: _RegisteredRules,
                         catalog: tuple[tuple[str, int], ...], layout: Mapping[str, int],
                         columns: bytes) -> JoinedGraph:
    words = memoryview(bytearray(columns)).cast("q")
    term_end = layout["terms"]
    record_end = term_end + layout["records"]
    count = layout["rules"]
    origin_end = record_end + count
    output_end = origin_end + count
    limit_end = output_end + count
    input_end = limit_end + layout["ports"]
    if input_end + count != len(words):
        raise RuntimeError("invalid packed planner columns")
    pool = words[:term_end]
    records = words[term_end:record_end]
    origins = words[record_end:origin_end]
    outputs = words[origin_end:output_end]
    limits = words[output_end:limit_end]
    inputs = words[limit_end:input_end]
    prices = words[input_end:].cast("B").cast("d")
    return JoinedGraph(tuple(modules), rules.names, catalog, pool, records, origins,
                       outputs, limits, inputs, prices, layout["vertices"], None)


def specialize(kernel: ModuleType, modules: Sequence[Module],
               available: Sequence[TypeId], goals: Sequence[TypeId],
               fuel: int, budget: int, *, _sources: Sequence[TypeId] = ()) -> list[Instance] | JoinedGraph | FirstMap | ScopedGrounding:
    """Enumerate ground instances in Elisa, then unpack in registration order."""
    if not goals or fuel < 0 or not 0 <= budget <= sys.maxsize:
        raise ValueError("specialization requires goals, nonnegative fuel and a valid budget")
    contracts = tuple(m.manifest.contract for m in modules)
    library = _grounding_library(contracts)
    if not _sources and library.scoped(available, goals):
        return ScopedGrounding()
    seeds = array("q")
    free = library.free
    join = free or (not _sources and library.may_need_sources(available, goals))
    forward = join and library.polymorphic
    rules = _rules_for_patterns(library.patterns, forward=forward, map_body=not join)
    constructors = rules.constructors.copy()
    targets = dict.fromkeys(available if join else goals)
    targets.update(dict.fromkeys(_sources))
    # Mapping a sequence introduces its element as the body goal. Ground
    # sequence producers supply the possible source goals.
    if not join:
        targets.update(dict.fromkeys(c.output for c in contracts if not c.polymorphic and elem_type(c.output) is not None))
    rules.encode_scope_words(constructors, seeds, targets)
    queries = array("q")
    identifiers = array("q", [0]) * len(goals) if forward else None
    if forward:
        rules.encode_scope_words(constructors, queries, goals)
    catalog, arities = rules.catalog_for(constructors)
    charges = array("d", (m.manifest.cost for m in modules)) if join else array("d")
    if join and not forward and hasattr(kernel, "install_joined"):
        try:
            packed = kernel.install_joined(arities, rules.tokens, rules.ends, seeds, charges, budget)
        except kernel.PlanningError as error:
            if error.code == 4:
                raise MemoryError("instances exceed max_specialization_bytes") from error
            raise
        return _packed_joined_graph(modules, rules, catalog, packed["layout"], packed["columns"])

    maximum = budget // 16
    capacity = min(maximum, max(128 if forward else 64, 4 * (len(rules.tokens) + len(seeds))))
    while True:
        pool = array("q", [0]) * capacity
        records = array("q", [0]) * capacity
        try:
            if join:
                # Every rule occupies at least two record words, every port one.
                origins = array("q", [0]) * (capacity // 2)
                outputs = array("q", [0]) * (capacity // 2)
                limits = array("q", [0]) * (capacity // 2)
                prices = array("d", [0.]) * (capacity // 2)
                inputs = array("q", [0]) * capacity
                columns = (arities, rules.tokens, rules.ends, seeds, charges,
                           pool, records, origins, outputs, limits, inputs, prices)
                if forward:
                    head = constructors.get(("seq", 1), -1)
                    used = kernel.forward(fuel, queries, identifiers, *columns, head, not free)
                    if used["source"] >= 0:
                        start = used["source"]
                        source = _decode(catalog, pool, start + 1, pool[start])
                        count = used["priority_outputs"]
                        priority: tuple[TypeId, ...] | None = None
                        final = used["final_source"]
                        if final >= 0:
                            candidate = _decode(catalog, inputs, final + 1, inputs[final])
                            priority = (source,) if source == candidate else (source, candidate)
                        elif count >= 0:
                            declared = (contracts[i].output for i in origins[:count])
                            priority = tuple(dict.fromkeys((source, *declared)))
                        return FirstMap(used["map_depth"], source, priority)
                else:
                    used = kernel.install(*columns)
            else:
                used = kernel.specialize(arities, rules.tokens, rules.ends, seeds, fuel,
                                         pool, records)
        except kernel.PlanningError as error:
            if error.code == 5 and library.input_determined:
                return ScopedGrounding()
            if error.code == 5:
                raise UnsupportedContract("reachable map source needs scopes beyond output-determined "
                                          "specialization") from error
            if error.code != 4:
                raise
            if capacity >= maximum:
                raise MemoryError("instances exceed max_specialization_bytes") from error
            capacity = min(maximum, 2 * capacity)
        else:
            break

    if join:
        del pool[used["terms"]:]
        del records[used["records"]:]
        for column in (origins, outputs, limits, prices):
            del column[used["rules"]:]
        del inputs[used["ports"]:]
        return JoinedGraph(tuple(modules), rules.names, catalog, pool, records, origins,
                           outputs, limits, inputs, prices, used["vertices"], identifiers)

    terms: dict[int, TypeId] = {}
    cursor = 0
    while cursor < used["terms"]:
        terms[cursor] = _decode(catalog, pool, cursor + 1, pool[cursor])
        cursor = pool[cursor]

    grouped: list[list[Instance]] = [[] for _ in modules]
    stream = iter(records[:used["records"]])
    for index in stream:
        output = terms[next(stream)]
        if index == len(modules):
            # The synthetic map-body dependency has one binding and one input.
            next(stream)
            next(stream)
            next(stream)
            continue
        module = modules[index]
        original = module.manifest.contract
        binding = tuple(sorted((name, _decode(catalog, pool, next(stream), next(stream)))
                               for name in rules.names[index]))
        arguments = tuple(terms[next(stream)] for _ in original.inputs)
        slots = tuple((tuple(terms[next(stream)] for _ in args), terms[next(stream)])
                      for args, _ in original.slots)
        contract = Contract(arguments, output, slots, original.relevant) if binding else original
        grouped[index].append(Instance(module, contract, index + 1, binding))
    return [item for group in grouped for item in group]


def map_witness(kernel: ModuleType, modules: Sequence[Module], available: Sequence[TypeId],
                goal: TypeId, first: FirstMap, cells: int) -> Plan | None:
    """Search a certified root-source list. Decode only the selected tree."""
    rules = _registered_rules([module.manifest.contract for module in modules], map_body=True)
    constructors = rules.constructors.copy()
    root, target, sources = array("q"), array("q"), array("q")
    rules.encode_scope_words(constructors, root, available)
    rules.encode_scope_words(constructors, target, (goal,))
    rules.encode_scope_words(constructors, sources, first.priority_sources or (first.source,))
    depth = first.depth + int(first.priority_sources is not None)
    catalog, arities = rules.catalog_for(constructors)
    limit = DEFAULT_SPECIALIZATION_BYTES // 16
    capacity = min(limit, max(128, 4 * (len(rules.tokens) + len(target) + len(sources))))
    while True:
        pool = array("q", [0]) * capacity
        records = array("q", [0]) * capacity
        try:
            witness = kernel.map_witness(arities, rules.tokens, rules.ends, root, target,
                                         sources, depth, cells, pool, records)
        except kernel.PlanningError as error:
            if error.code != 4:
                raise
            if capacity == limit:
                raise MemoryError("map search exceeds workspace") from error
            capacity = min(limit, 2 * capacity)
        else:
            break

    built: list[Plan] = []
    stream = iter(witness)
    for origin in stream:
        size = next(stream)
        if size < 0:
            return built[next(stream)]
        args = tuple(map(built.__getitem__, islice(stream, size)))
        if origin < 0:
            offset = -1 - origin
            if size:
                element = _decode(catalog, pool, offset + 2, pool[offset])
                built.append(Map(element, args[0], args[1]))
            else:
                built.append(Given(_decode(catalog, pool, offset + 1, pool[offset])))
        else:
            rule = records[origin]
            names = rules.names[rule]
            spans = iter(records[origin + 2:origin + 2 + 2 * len(names)])
            binding = tuple(sorted((name, _decode(catalog, pool, next(spans), next(spans)))
                                   for name in names))
            built.append(Apply(modules[rule], args, binding=binding))
    if built:
        raise RuntimeError("missing map witness root")
    return None


def _requests(program: _Program, requests: Iterable[tuple[Sequence[TypeId], Sequence[TypeId], int]],
              ) -> tuple[array[int], array[int], array[int], array[int]]:
    available, goals, bounds = (array("q") for _ in range(3))
    for inputs, targets, fuel in requests:
        if not targets or not 0 <= fuel <= sys.maxsize:
            raise ValueError("planning requires goals and nonnegative fuel")
        for terms, destination in ((inputs, available), (targets, goals)):
            for t in terms:
                term = parse_type(t)
                if type_variables(term) or canonical_type(t) != t:
                    raise ValueError("planning requires canonical ground types")
                program.encode(destination, term, {})
        bounds.extend((len(available), len(goals), fuel))
    arities = array("q", (arity for _, arity in program.constructors))
    return arities, available, goals, bounds


class CoverageBatch:
    """Screen independent planning requests with a shared native workspace.

    Supply (givens, alternative goals, fuel) triples. Each output pair is
    the first possibly reachable depth (zero excludes all alternatives)
    and the depth checked without competing or nested map sources.
    Positive reachability alone does not establish a valid ordered plan.
    """

    def __init__(self, modules: Sequence[Module],
                 requests: Sequence[tuple[Sequence[TypeId], Sequence[TypeId], int]], *,
                 workspace_bytes: int = DEFAULT_SPECIALIZATION_BYTES) -> None:
        from nca import native

        if not 0 <= workspace_bytes <= sys.maxsize:
            raise ValueError("invalid coverage workspace size")
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("coverage batches require native planning")
        program = _Program()
        for module in modules:
            contract = module.manifest.contract
            if contract.slots or not contract.variables <= frozenset().union(
                    *(variables_of(t) for t in contract.inputs)):
                raise UnsupportedContract("coverage requires input-determined rules without slots")
            program.register(_types(contract), forward=True)
        head = program.constructors.setdefault(("seq", 1), len(program.constructors))
        arities, available, goals, bounds = _requests(program, requests)
        self._columns = (arities, program.tokens, program.ends, available, goals, bounds, head)
        self._kernel = kernel
        self._limit = workspace_bytes // 24
        self._capacity = min(self._limit, max(64, 4 * len(program.tokens)))
        self._scratch = tuple(array("q", [0]) * self._capacity for _ in range(3))
        self._result = array("q", [0]) * (2 * len(requests))

    def run(self) -> memoryview:
        """Return a read-only view valid until the next invocation."""
        while True:
            try:
                self._kernel.coverage_batch(*self._columns, *self._scratch, self._result)
                return memoryview(self._result).toreadonly()
            except self._kernel.PlanningError as error:
                if error.code != 4:
                    raise
                if self._capacity >= self._limit:
                    raise MemoryError("coverage exceeds workspace_bytes") from error
                self._capacity = min(self._limit, 2 * self._capacity)
                self._scratch = tuple(array("q", [0]) * self._capacity for _ in range(3))


def _map_program(modules: Sequence[Module]) -> _Program:
    program = _Program()
    for module in modules:
        contract = module.manifest.contract
        if contract.slots or contract.free or not contract.variables <= frozenset().union(
                *(variables_of(t) for t in contract.inputs)):
            raise UnsupportedContract("map batches require input- and output-determined rules without slots")
        program.register(_types(contract))
    program.register((seq_type("?element"), "?element"))
    return program


class _MapWitnessResults:
    _scratch_columns = 4
    _kernel: ModuleType
    _catalog: tuple[tuple[str, int], ...]
    _names: list[tuple[str, ...]]
    _modules: tuple[Module, ...]
    _count: int
    _limit: int
    _ready = False

    def _allocate(self, words: int) -> None:
        self._words = words
        size = words // (self._scratch_columns + 1)
        self._scratch = tuple(array("q", [0]) * size for _ in range(self._scratch_columns))
        self._result = array("q", [0]) * (words - self._scratch_columns * size)
        self._view = memoryview(self._result).toreadonly()

    def _retry(self, error: BaseException, code: int) -> None:
        if code == 5:
            raise UnsupportedContract("map batch needs additional scopes or positions") from error
        if code != 4:
            raise error
        if self._words >= self._limit:
            raise MemoryError("map batch exceeds workspace or decision budget") from error
        self._allocate(min(self._limit, 2 * self._words))

    def _row_bounds(self, index: int) -> tuple[int, int]:
        if not self._ready:
            raise RuntimeError("run the map batch before inspecting it")
        if not 0 <= index < self._count:
            raise IndexError(index)
        return (self._result[index - 1] if index else self._count, self._result[index])

    def witness(self, index: int) -> memoryview:
        """Borrow one child-first witness row until the next run."""
        start, stop = self._row_bounds(index)
        return self._view[start:stop]

    def result(self, index: int) -> Plan | None:
        """Decode one inspected route from the last successful run."""
        cursor, stop = self._row_bounds(index)
        data = self._result
        built: list[Plan] = []

        def term() -> TypeId:
            nonlocal cursor
            start = cursor + 1
            cursor = start + data[cursor]
            return _decode(self._catalog, data, start, cursor)

        while cursor < stop:
            origin, size = data[cursor], data[cursor + 1]
            cursor += 2
            if origin == -1:
                built.append(Given(term()))
            elif origin == -2:
                element = term()
                built.append(Map(element, built[data[cursor]], built[data[cursor + 1]]))
            else:
                binding = tuple(sorted((name, term()) for name in self._names[origin]))
                args = tuple(built[i] for i in data[cursor:cursor + size])
                built.append(Apply(self._modules[origin], args, binding=binding))
            cursor += size
        return built[-1] if built else None


def _needs_positions(contract: Contract, given: Term) -> bool:
    """Can one output-determined instance demand this supplied type twice?"""
    if contract.free or len(contract.inputs) < 2:
        return False
    matches: list[dict[VarName, Term]] = []
    for pattern in contract.inputs:
        binding: dict[VarName, Term] = {}
        if match_type(parse_type(pattern), given, binding):
            if any(all(previous.get(k, v) == v for k, v in binding.items()) for previous in matches):
                return True
            matches.append(binding)
    return False


class PatternSearch(_MapWitnessResults):
    """A prepared open-argument query with reusable native search buffers.

    First occurrences of givens precede producers. A query needing a new map scope
    reports UnsupportedContract before returning a lower-priority witness.
    """

    _scratch_columns = 3

    def __init__(self, kernel: ModuleType, modules: Sequence[Module], available: Sequence[TypeId],
                 goal: TypeId, *, workspace_bytes: int = DEFAULT_SPECIALIZATION_BYTES,
                 decision_cells: int = DEFAULT_SPECIALIZATION_BYTES // 8) -> None:
        if not 0 <= workspace_bytes <= sys.maxsize or not 0 <= decision_cells <= sys.maxsize:
            raise ValueError("invalid pattern search budget")
        if any(m.manifest.contract.slots for m in modules):
            raise UnsupportedContract("open arguments cannot bind callable slots")
        if any(variables_of(t) or canonical_type(t) != t for t in (*available, goal)):
            raise UnsupportedContract("pattern search requires canonical ground requests")
        if not hasattr(kernel, "pattern_plan"):
            raise UnsupportedContract("rebuild native planning for open arguments")
        # Without a position obligation, Given selects the first occurrence.
        givens = Counter(available)
        program = _Program()
        for name, count in givens.items():
            if count > 1 and any(_needs_positions(m.manifest.contract, parse_type(name))
                                 for m in modules):
                raise UnsupportedContract(f"repeated arguments may require distinct positions of {name}")
            program.register((name,))
        for module in modules:
            program.register(_types(module.manifest.contract))
        sequence = program.constructors.setdefault(("seq", 1), len(program.constructors))
        target = array("q")
        program.encode(target, parse_type(goal), {})
        self._kernel = kernel
        self._modules = tuple(modules)
        self._names = program.names[len(givens):]
        self._catalog = tuple(program.constructors)
        self._count = 1
        arities = array("q", (arity for _, arity in self._catalog))
        self._columns = (arities, program.tokens, program.ends, len(givens), target, sequence)
        self._cells = decision_cells
        self._limit = workspace_bytes // 8
        self._allocate(min(self._limit, max(512, 16 * len(program.tokens))))

    def run(self, fuel: int) -> memoryview:
        """Borrow a child-first witness until the next call, empty if unreachable."""
        self._ready = False
        if not 0 < fuel <= sys.maxsize:
            raise ValueError("pattern search requires positive depth")
        while True:
            terms, links, trail = self._scratch
            if len(trail) < 2:
                raise MemoryError("pattern search needs a larger workspace")
            try:
                self._kernel.pattern_plan(*self._columns, fuel, self._cells,
                                          memoryview(terms)[:-1], memoryview(links)[:-1],
                                          trail, self._result)
            except self._kernel.PlanningError as error:
                if error.code == 7:
                    raise MemoryError("pattern search exceeds decision budget") from error
                if error.code == 5:
                    raise UnsupportedContract("open arguments require scoped map expansion") from error
                if error.code != 4:
                    raise
                if self._words >= self._limit:
                    raise MemoryError("pattern search exceeds workspace") from error
                self._allocate(min(self._limit, 2 * self._words))
            else:
                self._ready = True
                return self.witness(0)


class MapBatch(_MapWitnessResults):
    """Plan independent ground queries with native source discovery and search.

    Each request is (available types, goal, positive depth). Declarations must
    be determined by both their inputs and their output, without callable slots.
    An incomplete search raises UnsupportedContract for the whole batch.
    """

    def __init__(self, modules: Sequence[Module],
                 requests: Sequence[tuple[Sequence[TypeId], TypeId, int]], *,
                 workspace_bytes: int = DEFAULT_SPECIALIZATION_BYTES,
                 decision_cells: int = DEFAULT_SPECIALIZATION_BYTES // 8) -> None:
        from nca import native

        if not 0 <= workspace_bytes <= sys.maxsize or not 0 <= decision_cells <= sys.maxsize:
            raise ValueError("invalid map batch budget")
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("map batches require native planning")
        program = _map_program(modules)
        if any(depth <= 0 for _, _, depth in requests):
            raise ValueError("map batches require positive depths")
        arities, available, goals, bounds = _requests(
            program, ((root, (goal,), depth) for root, goal, depth in requests))
        self._columns = (arities, program.tokens, program.ends, available, goals, bounds, decision_cells)
        self._catalog = tuple(program.constructors)
        self._names = program.names
        self._modules = tuple(modules)
        self._kernel = kernel
        self._count = len(requests)
        self._limit = workspace_bytes // 8
        self._ready = False
        self._allocate(min(self._limit, max(640, 20 * len(program.tokens), 64 * self._count)))

    def _allocate(self, words: int) -> None:
        super()._allocate(words)
        self._arguments = (*self._columns, *self._scratch, self._result)

    def run(self) -> memoryview:
        """Return packed witnesses valid until the next run, without decoding trees."""
        self._ready = False
        while True:
            try:
                used = self._kernel.map_batch(*self._arguments)
            except self._kernel.PlanningError as error:
                self._retry(error, error.code)
            else:
                self._ready = True
                return self._view[:used]


class MapPlanner(_MapWitnessResults):
    """Reuse a catalog and workspace for changing batches of ground queries.

    Register all types the caller may supply as givens or goals. A request
    buffer contains triples of exclusive given handle end, goal handle, and
    positive depth. Both request buffers hold signed 64-bit words.
    """

    _scratch_columns = 5

    def __init__(self, modules: Sequence[Module], types: Iterable[TypeId], *,
                 workspace_bytes: int = DEFAULT_SPECIALIZATION_BYTES,
                 decision_cells: int = DEFAULT_SPECIALIZATION_BYTES // 8) -> None:
        from nca import native

        if not 0 <= workspace_bytes <= sys.maxsize or not 0 <= decision_cells <= sys.maxsize:
            raise ValueError("invalid map batch budget")
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("map batches require native planning")
        program = _map_program(modules)
        terms, limits = array("q"), array("q")
        self._handles: dict[TypeId, int] = {}
        for kind in types:
            if kind in self._handles:
                continue
            term = parse_type(kind)
            if type_variables(term) or canonical_type(kind) != kind:
                raise ValueError("planning requires canonical ground types")
            self._handles[kind] = len(limits)
            program.encode(terms, term, {})
            limits.append(len(terms))
        arities = array("q", (arity for _, arity in program.constructors))
        self._columns = (arities, program.tokens, program.ends, terms, limits)
        self._type_terms = memoryview(terms).toreadonly()
        self._type_limits = limits
        self._catalog = tuple(program.constructors)
        self._names = program.names
        self._modules = tuple(modules)
        self._kernel = kernel
        self._cells = decision_cells
        self._limit = workspace_bytes // 8
        self._count = 0
        self._allocate(min(self._limit, max(768, 24 * len(program.tokens))))

    def type_handle(self, kind: TypeId) -> int:
        """Return the handle for a type registered with this planner."""
        return self._handles[kind]

    def type_tokens(self, kind: TypeId) -> memoryview:
        """Borrow the registered prefix tokens in this planner's catalog."""
        handle = self.type_handle(kind)
        start = self._type_limits[handle - 1] if handle else 0
        return self._type_terms[start:self._type_limits[handle]]

    def contract_columns(self) -> tuple[memoryview, memoryview, memoryview]:
        """Borrow constructor arities and the registered expert patterns and ends."""
        arities, patterns, ends, _, _ = self._columns
        expert_ends = memoryview(ends)[:-1].toreadonly()
        end = expert_ends[-1] if expert_ends else 0
        return memoryview(arities).toreadonly(), memoryview(patterns)[:end].toreadonly(), expert_ends

    def ground_tokens(self, kind: TypeId) -> memoryview:
        """Encode a concrete type using only this catalog's constructors."""
        if kind in self._handles:
            return self.type_tokens(kind)
        term = parse_type(kind)
        if type_variables(term) or canonical_type(kind) != kind:
            raise ValueError("execution requires a canonical ground type")
        program = _Program()
        program.constructors = {constructor: i for i, constructor in enumerate(self._catalog)}
        program.encode(program.tokens, term, {})
        if len(program.constructors) != len(self._catalog):
            raise KeyError(kind)
        return memoryview(program.tokens).toreadonly()

    def run(self, givens: array[int] | memoryview, requests: array[int] | memoryview) -> memoryview:
        """Execute a batch and return packed witnesses until the next run."""
        self._ready = False
        while True:
            try:
                used = self._kernel.map_indexed_batch(
                    *self._columns, givens, requests, self._cells, *self._scratch, self._result)
            except self._kernel.PlanningError as error:
                self._retry(error, error.code)
            else:
                self._count = len(requests) // 3
                self._ready = True
                return self._view[:used]
