"""Ground minimum-cost and Pareto problems for the standalone Elisa planner."""

from __future__ import annotations

import operator
import sys
from array import array
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from functools import cached_property, partial
from itertools import islice
from typing import TYPE_CHECKING

from nca import native
from nca.abi import Contract, Manifest, Module, TypeId, elem_type, variables_of
from nca.planner.positions import PositionGraph
from nca.planner.scoped import ScopedGraph, install_scopes
from nca.planner.specialize import (
    DEFAULT_SPECIALIZATION_BYTES,
    FirstMap,
    Instance,
    JoinedGraph,
    ScopedGrounding,
    UnsupportedContract as UnsupportedContract,
    _immutable_charges,
    _immutable_pattern,
    scoped_fallback,
    specialize,
    supported_instances,
)
from nca.planner.terms import Apply, Given, Map, Plan

if TYPE_CHECKING:
    from nca.optimize import Option


DEFAULT_EXPANSION_BYTES = 64 * 1024 * 1024
"""Additional packed graph storage for required input positions."""

DEFAULT_FRONTIER_BYTES = 64 * 1024 * 1024
"""Maximum retained decision buffer storage for a Pareto batch."""


def _resizable_column(values: array | memoryview) -> array:
    if isinstance(values, array):
        return values
    result = array(values.format)
    result.frombytes(values.cast("B"))
    return result


def _nonnegative(value: float) -> bool:
    return isinstance(value, (int, float)) and 0 <= value <= sys.float_info.max


def _packable(value: float) -> bool:
    """Elisa validates doubles. Check other values before conversion can lose information."""
    return type(value) is float or _nonnegative(value)


def priced(modules: Sequence[Module], expected: bool) -> bool:
    """Whether every module has a nonnegative cost and one nonnegative charge per slot."""
    return _complete_prices((module.manifest for module in modules), expected)


def _complete_prices(manifests: Iterable[Manifest], expected: bool) -> bool:
    for m in manifests:
        calls = m.expected_calls if expected and m.expected_calls is not None else m.calls
        if (not _nonnegative(m.cost)
                or len(calls) != len(m.contract.slots)
                or any(not _nonnegative(c.fixed) or not _nonnegative(c.per_element) for c in calls)):
            return False
    return True


def supported(modules: Sequence[Module], expected: bool, available: Sequence[TypeId],
              goals: Sequence[TypeId]) -> bool:
    """Require native specialization and complete, nonnegative prices."""
    return priced(modules, expected) and grounded(modules, available, goals)


def grounded(modules: Sequence[Module], available: Sequence[TypeId],
             goals: Sequence[TypeId]) -> bool:
    """Require native specialization. Prices are needed only by priced queries."""
    return (not any(m.manifest.contract.variables for m in modules)
            or supported_instances(modules, available, goals))


def _immutable_declaration(manifest: Manifest, expected: bool) -> bool:
    """Only reuse concrete, immutable ABI data. Ignore unrelated expert metadata."""
    return _immutable_charges(manifest, expected) and _immutable_pattern(manifest.contract)


# Request inputs and goals do not affect price completeness.
_recent_prices: tuple[tuple[Manifest, ...], bool, bool] | None = None


def _registered_prices(manifests: tuple[Manifest, ...], expected: bool) -> bool:
    global _recent_prices
    recent = _recent_prices
    if (recent is not None and expected == recent[1] and len(manifests) == len(recent[0])
            and all(map(operator.is_, manifests, recent[0]))):
        return recent[2]
    complete = _complete_prices(manifests, expected)
    if all(_immutable_declaration(m, expected) for m in manifests):
        _recent_prices = manifests, expected, complete
    return complete


@dataclass(frozen=True, slots=True, eq=False)
class _Registration:
    manifests: tuple[Manifest, ...]
    root: tuple[TypeId, ...]
    goals: tuple[TypeId, ...]
    expected: bool

    def matches(self, other: _Registration) -> bool:
        return (self.expected == other.expected and len(self.manifests) == len(other.manifests)
                and all(map(operator.is_, self.manifests, other.manifests))
                and self.root == other.root and self.goals == other.goals)


@dataclass(frozen=True, slots=True, eq=False)
class _Layout:
    names: tuple[TypeId, ...]
    targets: dict[TypeId, int]
    scopes: tuple[tuple[TypeId, ...], ...]
    shared_root: bool
    given_limits: array[int]
    given_vertices: array[int]
    sequence_ids: dict[TypeId, int]
    sequences: array[int]
    outputs: tuple[TypeId, ...]


@dataclass(frozen=True, slots=True, eq=False)
class _DeclarationTemplate:
    """Private unexpanded columns. Installed planners always copy into their own arrays."""

    layout: _Layout
    outputs: array[int]
    splits: array[int]
    ends: array[int]
    inputs: array[int]
    prices: array[float]
    fixed: array[float]
    rates: array[float]


# One recent library. Admit only on repeated installation, so a changing
# stream of declarations pays neither the snapshot copy nor its validation.
_recent: tuple[_Registration | None, _DeclarationTemplate | None] = (None, None)


class GroundPlanner:
    """Install ground rules once. Each vertex names a type in an input scope.

    Rebuild the snapshot after registration or manifest changes. Include
    additional sequence targets in goals if absent from the library and inputs.
    """

    _names: Sequence[TypeId]
    _targets: dict[TypeId, int]
    _width: int
    _given: bytearray
    _optional: array[int] | None
    _outputs: array[int] | memoryview
    _splits: array[int]
    _ends: array[int] | memoryview
    _inputs: array[int] | memoryview
    _prices: array[float] | memoryview
    _fixed: array[float]
    _rates: array[float]

    def __init__(self, modules: Sequence[Module], available: Sequence[TypeId], *,
                 goals: Sequence[TypeId] = (), expected: bool = False,
                 required: frozenset[int] = frozenset(),
                 max_expansion_bytes: int = DEFAULT_EXPANSION_BYTES,
                 specialization_fuel: int | None = None,
                 max_specialization_bytes: int = DEFAULT_SPECIALIZATION_BYTES,
                 _probe: bool = False,
                 _prepared: list[Instance] | JoinedGraph | FirstMap | ScopedGrounding | None = None) -> None:
        modules = tuple(modules)
        root, goals = tuple(available), tuple(goals)
        registration = _Registration(tuple(m.manifest for m in modules), root, goals, expected)
        previous, template = _recent
        repeated = previous is not None and registration.matches(previous)
        if not repeated:
            template = None
        # Only immutable ground libraries have reusable templates.
        generic = template is None and any(m.contract.variables for m in registration.manifests)
        if generic and not supported_instances(modules, available, goals):
            for module in modules:
                contract = module.manifest.contract
                missing = contract.variables.difference(*(variables_of(t) for t in contract.inputs))
                if missing:
                    names = ", ".join(f"?{name}" for name in sorted(missing))
                    raise UnsupportedContract(
                        f"forward grounding cannot determine {names} from the inputs of "
                        f"{module.manifest.module_id}")
            raise UnsupportedContract(
                "expected ground, output-determined or finite single-scope contracts")
        # Without complete prices the graph still answers depth and prefix queries.
        # Native population validates all ground prices. Specialization may
        # omit declarations, so validate the whole generic library up front.
        self._priced = not generic or _registered_prices(registration.manifests, expected)
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("ground planning requires the native planning extension")
        self._kernel = kernel
        self._planning_error = kernel.PlanningError
        self._shallow = kernel.shallow
        self._depths = kernel.depths
        self._extract = kernel.extract
        self._solve = kernel.solve
        self._pareto = kernel.pareto
        self._schedule = array("q")
        self._order_cells = max_specialization_bytes // 8
        self._scoped = kernel.scoped
        if any(not 0 <= i < len(root) for i in required):
            raise ValueError("required position outside available inputs")
        if not 0 <= max_expansion_bytes <= sys.maxsize:
            raise ValueError("invalid expansion budget")
        self._priority_probe = False
        self._depth_limit: int | None = None
        map_sources: tuple[TypeId, ...] | None = None
        if generic:
            if specialization_fuel is None or not goals:
                raise ValueError("provide ground goals and specialization_fuel for generic contracts")
            if any(variables_of(t) for t in (*root, *goals)):
                raise ValueError("expected ground goals and inputs")
            self._depth_limit = specialization_fuel
            instances = _prepared if _prepared is not None else specialize(
                kernel, modules, root, goals, specialization_fuel, max_specialization_bytes)
            if (isinstance(instances, FirstMap) and instances.depth < specialization_fuel
                    and not _probe and scoped_fallback(modules)):
                # Forward grounding reaches every map scope the depth allows.
                instances = ScopedGrounding()
            if isinstance(instances, FirstMap):
                self._depth_limit = instances.depth
                if instances.depth < specialization_fuel and not _probe:
                    raise UnsupportedContract("map source needs scopes beyond output-determined "
                                              f"depth {instances.depth}")
                source = instances.source
                if _probe and instances.priority_sources is not None:
                    self._priority_probe = True
                    map_sources = instances.priority_sources
                else:
                    map_sources = (source,)
                self._depth_limit += int(self._priority_probe)
                instances = specialize(kernel, modules, root, goals, self._depth_limit,
                                       max_specialization_bytes, _sources=map_sources)
                if not isinstance(instances, list):
                    raise RuntimeError("expected output-directed instances")
        else:
            instances = None
        self._ground_modules: tuple[Module, ...] | None = None
        self._instances: Sequence[Instance] = ()
        self._declarations = array("q")
        self._joined: JoinedGraph | None = None
        self._scoped_graph: ScopedGraph | None = None
        self._implicit_positions: bool | None = None
        self._required = required
        self._expansion_budget = max_expansion_bytes
        if isinstance(instances, JoinedGraph):
            self._install_joined(instances, root, goals, required)
        elif isinstance(instances, ScopedGrounding):
            self._install_scoped(install_scopes(
                kernel, modules, root, goals, specialization_fuel or 0, max_specialization_bytes,
                priced=self._priced, expected=expected), root, goals, required)
        else:
            if instances is None:
                self._ground_modules = modules
            self._install_instances(registration, instances, required, map_sources, repeated, template)
        self._base_rules = len(self._outputs)
        self._base_width = self._width
        self._offset = 0
        self._origins = array("q")
        self._positions: tuple[int | None, ...] = ()
        if required:
            ordered = sorted(required)
            first = {root[i]: i for i in reversed(range(len(root)))}
            self._positions = tuple(None if first[root[i]] == i else i for i in ordered)
            vertices = array("q", (self._targets[root[i]] for i in ordered))
            base = dict(vertices=self._width, rules=len(self._outputs), ports=len(self._inputs))
            try:
                extra = kernel.size(self._type_count, len(ordered), self._outputs, self._splits,
                                    self._ends, max_expansion_bytes)
            except kernel.PlanningError as error:
                if error.code == 4:
                    raise MemoryError("required positions exceed max_expansion_bytes") from error
                raise
            outputs = _resizable_column(self._outputs)
            ends = _resizable_column(self._ends)
            inputs = _resizable_column(self._inputs)
            prices = _resizable_column(self._prices)
            self._given.extend(bytes(extra["vertices"]))
            for indices in (outputs, self._splits, ends, self._origins):
                indices.extend(array("q", [0]) * extra["rules"])
            prices.extend(array("d", [0.]) * extra["rules"])
            inputs.extend(array("q", [0]) * extra["ports"])
            for coefficients in (self._fixed, self._rates):
                coefficients.extend(array("d", [0.]) * extra["ports"])
            self._offset = kernel.expand(self._type_count, vertices, base, self._given, outputs,
                                         self._splits, ends, inputs, prices,
                                         self._fixed, self._rates, self._origins)
            self._outputs, self._ends, self._inputs, self._prices = outputs, ends, inputs, prices
            self._width = len(self._given)

        if (self._joined is not None and self._base_rules and self._depth_limit
                and self._joined.needs_order(root)):
            # Ground outputs stabilize one step after reachability. A
            # generic producer can keep passing on changes in input order.
            rows = (self._depth_limit if self._joined.forward else
                    min(self._depth_limit, self._base_width + 2))
            if rows * len(self._outputs) > max_specialization_bytes // 8:
                raise MemoryError("binding order exceeds max_specialization_bytes")
            order = array("q", [0]) * (rows * len(self._outputs))
            ports = self._ends[self._base_rules - 1]
            kernel.precedence(memoryview(self._given)[:self._base_width],
                              memoryview(self._outputs)[:self._base_rules],
                              memoryview(self._ends)[:self._base_rules],
                              memoryview(self._inputs)[:ports], self._joined.origins,
                              self._joined.records, self._origins, order)
            self._solve = partial(kernel.ordered_solve, order)
            self._pareto = partial(kernel.ordered_pareto, order)
            self._schedule = order

        if self._depth_limit is not None:
            # Other vertices may be discovered too late for a root-depth solve.
            self._targets = {goal: self._targets[goal] for goal in goals}

    def _install_joined(self, graph: JoinedGraph, root: tuple[TypeId, ...],
                        goals: Sequence[TypeId], required: frozenset[int]) -> None:
        # Native vertices follow first occurrence, givens before outputs.
        # Goals outside the pool have no producers and stay unreachable.
        types = dict.fromkeys(root)
        given = len(types)
        if graph.goal_vertices is None:
            types.update(dict.fromkeys(m.manifest.contract.output for m in graph.modules))
            if len(types) != graph.vertices:
                raise RuntimeError("inconsistent native vertex catalog")
            types.update(dict.fromkeys(goals))
            self._width = len(types)
        else:
            # Generated terms stay encoded. Only givens need names for
            # materialization, and queries carry native vertex numbers.
            self._width = graph.vertices
        self._names = tuple(types)
        self._targets = {name: i for i, name in enumerate(types)}
        if graph.goal_vertices is not None:
            self._targets.update(zip(goals, graph.goal_vertices, strict=True))
        self._type_count = self._width
        self._given = bytearray([1]) * given + bytearray(self._width - given)
        self._optional = array("q", range(given)) if not required and given == len(root) else None
        self._joined = graph
        self._scopes: tuple[tuple[str, ...], ...] = (root,)
        self._scope_givens = (array("q", [len(root)]), array("q", (self._targets[t] for t in root)))
        self._implicit_positions = bool(required) or any(
            not c.free and len(c.inputs) > 1 and (c.polymorphic or any(
                c.inputs.count(t) > 1 for t in root))
            for c in (m.manifest.contract for m in graph.modules))
        self._outputs = graph.outputs
        self._ends = graph.limits
        self._splits = array("q", [0]) if self._ends else array("q")
        if self._ends:
            self._splits.frombytes(memoryview(self._ends)[:-1].cast("B"))
        self._inputs = graph.inputs
        self._prices = graph.prices
        self._fixed = array("d", [0.]) * len(self._inputs)
        self._rates = array("d", [0.]) * len(self._inputs)

    def _install_scoped(self, graph: ScopedGraph, root: tuple[TypeId, ...],
                        goals: Sequence[TypeId], required: frozenset[int]) -> None:
        # Elisa numbered the types and scopes; names and instances decode on use.
        self._scoped_graph = graph
        self._names = graph.names
        self._targets = dict(zip(root, graph.given_types, strict=True))
        self._targets.update(zip(goals, graph.goal_types, strict=True))
        self._type_count = graph.types
        self._width = graph.types * graph.scopes
        self._instances = graph.installed
        self._scope_givens = graph.scope_givens
        self._implicit_positions = graph.repeated_supplied
        self._given = graph.given
        self._declarations = graph.origins
        self._outputs, self._splits, self._ends, self._inputs = (
            graph.outputs, graph.splits, graph.ends, graph.inputs)
        self._prices, self._fixed, self._rates = graph.prices, graph.fixed, graph.rates
        self._optional = (array("q", graph.given_types) if not required and graph.independent
                          else None)

    def _install_instances(self, registration: _Registration, instances: Sequence[Instance] | None,
                           required: frozenset[int], map_sources: tuple[TypeId, ...] | None,
                           repeated: bool, template: _DeclarationTemplate | None) -> None:
        global _recent
        kernel = self._kernel
        root, goals, expected = registration.root, registration.goals, registration.expected
        if instances is None:
            manifests = registration.manifests
        else:
            self._instances = instances
            manifests = tuple(item.module.manifest for item in instances)
        if template is None:
            contracts = (tuple(m.contract for m in manifests) if instances is None else
                         tuple(item.contract for item in instances))
            scopes = {root: None}
            outputs = tuple(contract.output for contract in contracts)
            types = dict.fromkeys((*root, *goals, *outputs))
            template_ports = 0
            shared_root = False
            for contract in contracts:
                template_ports += len(contract.inputs) + len(contract.slots)
                for name in contract.inputs:
                    types[name] = None
                for inputs, target in contract.slots:
                    scopes[inputs] = None
                    shared_root |= inputs == root
                    for name in inputs:
                        types[name] = None
                    types[target] = None
            for name in tuple(types):
                if variables_of(name):
                    raise ValueError("expected ground types")
                while (element := elem_type(name)) is not None:
                    types[element] = None
                    if map_sources is None or name in map_sources:
                        scopes[(element,)] = None
                    name = element
            if not types:
                raise ValueError("include at least one goal or registered type")
            ids = {name: i for i, name in enumerate(types)}
            scope_ids = {scope: i for i, scope in enumerate(scopes)}
            # The recursive planner additionally requires supplied positions
            # for repeated argument types, including in slot and map scopes.
            given_vertices, given_limits = array("q"), array("q")
            sequence_ids: dict[TypeId, int] = {}
            sequences = array("q")
            for name in types:
                element = elem_type(name)
                if element is not None:
                    sequence_ids[name] = len(sequence_ids)
                    sequences.extend((ids[name], ids[element], scope_ids.get((element,), -1)))

            for scope in scopes:
                for name in scope:
                    given_vertices.append(ids[name])
                given_limits.append(len(given_vertices))

            names = tuple(types)
            ordered_scopes = tuple(scopes)
        else:
            layout = template.layout
            names, ids = layout.names, layout.targets.copy()
            ordered_scopes, shared_root = layout.scopes, layout.shared_root
            given_limits = layout.given_limits[:]
            # Native registration relocates local type IDs in place.
            given_vertices = layout.given_vertices[:]
            sequence_ids, sequences = layout.sequence_ids, layout.sequences
            outputs = layout.outputs
            template_ports = len(template.inputs)
        self._names, self._targets = names, ids
        self._scopes = ordered_scopes
        self._scope_givens = (given_limits, given_vertices)
        width = self._type_count = len(names)
        self._width = len(ordered_scopes) * width
        self._given = bytearray(self._width)

        sources: Sequence[int] = ()
        if map_sources is not None:
            # Only the root can map within the certified depth.
            sources = tuple(sequence_ids[name] for name in map_sources)
        limits = array("q", [len(sources)]) * len(ordered_scopes)
        if sequence_ids and map_sources is None:
            # Elisa admits each scope's givens before the declared and
            # specialized producer outputs, in that order (THEORY §2.2).
            source_order = outputs
            if instances is not None:
                declared = sorted(
                    (item for item in instances if not item.module.manifest.contract.polymorphic),
                    key=lambda item: item.generation)
                source_order = (*(item.contract.output for item in declared), *outputs)
            # Each scope contributes at most one row per produced sequence
            # plus its own givens. Keep row IDs packed across both calls.
            capacity = len(ordered_scopes) * len(sequence_ids)
            if len(sequence_ids) > len(manifests):
                # Destination-only types can greatly outnumber producers.
                produced = len(sequence_ids.keys() & outputs)
                capacity = min(capacity, len(ordered_scopes) * produced + len(given_vertices))
            rows = array("q", [0]) * capacity
            written = kernel.map_sources_into(given_vertices, given_limits,
                                              [sequence_ids.get(name, -1) for name in names],
                                              [ids[name] for name in source_order], limits, rows)
            if written > capacity:
                raise RuntimeError("sequence source count exceeds registration bound")
            sources = rows if written == capacity else memoryview(rows)[:written]

        maps = len(sequence_ids) * len(sources)
        rules = len(ordered_scopes) * len(manifests) + maps
        ports = len(ordered_scopes) * template_ports + 2 * maps
        self._declarations = array("q", [0]) * rules
        self._outputs = array("q", [0]) * rules
        self._splits = array("q", [0]) * rules
        self._ends = array("q", [0]) * rules
        self._inputs = array("q", [0]) * ports
        self._prices = array("d", [0.]) * rules
        self._fixed = array("d", [0.]) * ports
        self._rates = array("d", [0.]) * ports

        count = len(manifests)
        if template is not None:
            self._outputs[:count] = template.outputs
            self._splits[:count] = template.splits
            self._ends[:count] = template.ends
            self._inputs[:template_ports] = template.inputs
            self._prices[:count] = template.prices
            self._fixed[:template_ports] = template.fixed
            self._rates[:template_ports] = template.rates
        else:
            self._pack_declarations(contracts, manifests, scope_ids, expected)
            if instances is None:
                if (repeated and self._priced and all(type(t) is str for t in (*root, *goals))
                        and all(_immutable_declaration(m, expected) for m in manifests)):
                    layout = _Layout(names, ids.copy(), ordered_scopes, shared_root, given_limits[:],
                                     given_vertices[:], sequence_ids, sequences, outputs)
                    template = _DeclarationTemplate(
                        layout, self._outputs[:count],
                        self._splits[:count], self._ends[:count], self._inputs[:template_ports],
                        self._prices[:count], self._fixed[:template_ports], self._rates[:template_ports])
                _recent = registration, template
        columns = (width, count, sequences, sources, limits, self._declarations,
                   self._outputs, self._splits, self._ends, self._inputs)
        try:
            filled = kernel.register_ground(given_limits, given_vertices, self._given,
                                            *columns, self._prices, self._fixed, self._rates)
        except self._planning_error as error:
            if error.code != 3:  # PlanningError.InvalidCost
                raise
            # Givens are already absolute. Retry only template expansion,
            # without charges, to retain reachability and position queries.
            self._priced = False
            self._prices = array("d", [0.]) * rules
            self._fixed = array("d", [0.]) * ports
            self._rates = array("d", [0.]) * ports
            filled = kernel.populate(*columns, self._prices, self._fixed, self._rates)
        if filled != rules:
            raise RuntimeError("incomplete native scope expansion")

        # A root shared with a slot or a map body must retain its fixed
        # givens. Map source discovery may itself depend on availability.
        independent = (not required and len(set(root)) == len(root)
                       and not sequence_ids and not shared_root)
        self._optional = array("q", (self._targets[t] for t in root)) if independent else None

    def _pack_declarations(self, contracts: tuple[Contract, ...], manifests: tuple[Manifest, ...],
                           scope_ids: dict[tuple[TypeId, ...], int], expected: bool) -> None:
        # Slot inputs are absolute, ordinary inputs local.
        ids, width = self._targets, self._type_count
        port = 0
        for index, contract in enumerate(contracts):
            m = manifests[index]
            self._outputs[index] = ids[contract.output]
            calls = m.expected_calls if expected and m.expected_calls is not None else m.calls
            if self._priced:
                self._priced = len(calls) == len(contract.slots) and _packable(m.cost)
                if self._priced:
                    self._prices[index] = m.cost
            for slot, (inputs, target) in enumerate(contract.slots):
                self._inputs[port] = scope_ids[inputs] * width + ids[target]
                if self._priced:
                    charge = calls[slot]
                    self._priced = _packable(charge.fixed) and _packable(charge.per_element)
                    if self._priced:
                        self._fixed[port] = charge.fixed
                        self._rates[port] = charge.per_element
                port += 1
            self._splits[index] = port
            for arg in contract.inputs:
                self._inputs[port] = ids[arg]
                port += 1
            self._ends[index] = port

    def _check_priced(self) -> None:
        if not self._priced:
            raise UnsupportedContract("priced queries need a nonnegative cost and one "
                                      "nonnegative charge per slot for every module")

    def _check_depth(self, fuel: int) -> None:
        if fuel < 0:
            raise ValueError("fuel must be nonnegative")
        if self._depth_limit is not None and fuel > self._depth_limit:
            raise ValueError("fuel exceeds specialization_fuel")

    def _given_plan(self, node: int) -> Given:
        position = None
        if node >= self._base_width:
            subset = (node - self._base_width) // self._type_count + 1
            position = self._positions[subset.bit_length() - 1]
        return Given(self._names[node % self._type_count], position)

    @cached_property
    def _positional(self) -> PositionGraph | None:
        needed = self._implicit_positions
        if needed is None:
            # Only the first scope's templates use local argument indices.
            count = len(self._instances if self._ground_modules is None else self._ground_modules)
            needed = self._kernel.needs_positions(
                self._type_count, memoryview(self._given)[:self._base_width],
                memoryview(self._splits)[:count], memoryview(self._ends)[:count], self._inputs)
        if not needed:
            return None
        patterns = (b"" if self._joined is None else
                    bytes(bool(m.manifest.contract.free) for m in self._joined.modules))
        return PositionGraph.install(
            self._kernel, self._type_count, *self._scope_givens, self._required,
            self._expansion_budget, self._outputs, self._splits, self._ends, self._inputs,
            self._generations, self._base_rules, patterns)

    def _materialize(self, records: list[int], graph: PositionGraph | None = None,
                     ) -> list[tuple[int, Plan]]:
        """Convert native dependency-ordered records to public immutable terms."""
        built: list[Plan] = []
        roots: list[tuple[int, Plan]] = []
        stream = iter(records)
        for index in stream:
            arity = next(stream)
            if arity < 0:
                roots.append((index, built[next(stream)]))
            elif index < 0:
                if graph is None:
                    built.append(self._given_plan(-1 - index))
                else:
                    node = -1 - index
                    position = graph.positions[node]
                    built.append(Given(self._names[graph.vertices[node] % self._type_count],
                                       None if position < 0 else position))
            else:
                if graph is not None:
                    index = graph.origins[index]
                elif index >= self._base_rules:
                    index = self._origins[index - self._base_rules]
                values = tuple(map(built.__getitem__, islice(stream, arity))) if arity else ()
                if self._joined is not None:
                    built.append(Apply(self._joined.module(index), values,
                                       binding=self._joined.binding(index)))
                elif (origin := self._declarations[index]) < 0:
                    built.append(Map(self._names[-1 - origin], values[0], values[1]))
                elif self._ground_modules is not None:
                    slots = self._splits[origin] - (self._ends[origin - 1] if origin else 0)
                    built.append(Apply(self._ground_modules[origin], values[slots:], values[:slots]))
                else:
                    item = self._instances[origin]
                    slots = len(item.contract.slots)
                    built.append(Apply(item.module, values[slots:], values[:slots], item.binding))
        return roots

    @cached_property
    def _search_columns(self) -> tuple[bytearray, array[int] | memoryview,
                                       array[int] | memoryview, array[int] | memoryview, int]:
        graph = self._positional
        if graph is None:
            return self._given, self._outputs, self._ends, self._inputs, self._offset
        return graph.given, graph.outputs, graph.ends, graph.inputs, 0

    @cached_property
    def _binding_columns(self) -> tuple[memoryview, ...]:
        """Retain the unconstrained producer graph for ranking free bindings."""
        graph = self._positional
        rules = self._base_rules
        return (memoryview(self._given)[:self._base_width], memoryview(self._outputs)[:rules],
                memoryview(self._ends)[:rules], memoryview(self._inputs)[:self._ends[rules - 1]],
                memoryview(self._generations)[:rules],
                memoryview(self._outputs)[:0] if graph is None else memoryview(graph.origins))

    @cached_property
    def _ordered_search(self) -> Callable[..., list[int]]:
        graph = self._positional
        given, outputs, ends, inputs, _ = self._search_columns
        return partial(self._kernel.ordered_witness, *self._binding_columns,
                       self._generations if graph is None else graph.generations,
                       given, outputs, ends, inputs)

    def shallow(self, goal: TypeId, *, fuel: int = 8,
                max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> Plan | None:
        """First declaration-order witness at the first feasible depth.

        The limit applies to the decision table. Binding schedules use
        the specialization budget.
        """
        self._check_depth(fuel)
        if not 0 <= max_workspace_bytes <= sys.maxsize:
            raise ValueError("invalid decision budget")
        given, outputs, ends, inputs, offset = self._search_columns
        try:
            if outputs and self._schedule and self._positional is not None:
                records = self._ordered_search(offset + self._targets[goal], fuel,
                                               max_workspace_bytes // 8, self._order_cells,
                                               False, array("q", [-1]))
            else:
                records = self._shallow(self._schedule if outputs else outputs, given, outputs, ends, inputs,
                                        offset + self._targets[goal], fuel,
                                        max_workspace_bytes // 8)
        except self._planning_error as error:
            if error.code == 4:
                raise MemoryError("shallow decision or binding schedule budget exceeded") from error
            raise
        return self._materialize(records, self._positional)[0][1] if records else None

    @cached_property
    def _generations(self) -> array[int]:
        if self._scoped_graph is not None:
            registrations = self._scoped_graph.generations
            origins, records = self._declarations, array("q")
        elif self._joined is None:
            registrations = (array("q", range(1, len(self._ground_modules) + 1))
                             if self._ground_modules is not None else
                             array("q", (item.generation for item in self._instances)))
            origins, records = self._declarations, array("q")
        else:
            registrations = array("q", range(1, len(self._joined.modules) + 1))
            origins, records = self._joined.origins, self._joined.records
        result = array("q", [0]) * len(self._outputs)
        self._kernel.generations(self._given, self._outputs, self._ends, self._inputs,
                                 registrations, origins, records, self._origins, result)
        return result

    def stable(self, goal: TypeId, *, fuel: int = 8,
               max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> tuple[int, int, Plan] | None:
        """Return the first feasible prefix, shallowest depth in it and witness."""
        self._check_depth(fuel)
        if not 0 <= max_workspace_bytes <= sys.maxsize:
            raise ValueError("invalid decision budget")
        given, outputs, ends, inputs, offset = self._search_columns
        graph = self._positional
        generations = self._generations if graph is None else graph.generations
        prefix = array("q", [-1])
        try:
            if self._schedule and outputs:
                records = self._ordered_search(offset + self._targets[goal], fuel,
                                               max_workspace_bytes // 8, self._order_cells,
                                               True, prefix)
            else:
                records = self._kernel.stable(
                    generations, given, outputs, ends, inputs, offset + self._targets[goal],
                    fuel, max_workspace_bytes // 8, prefix)
        except self._planning_error as error:
            if error.code == 4:
                raise MemoryError("stable decision or binding schedule budget exceeded") from error
            raise
        if prefix[0] < 0:
            return None
        (node, route), = self._materialize(records, graph)
        return prefix[0], node // len(given) + 1, route

    def scoped_prefixes(self, masks: bytes | bytearray | memoryview, goal: TypeId, *,
                        fuel: int = 8) -> array[int]:
        """First feasible prefix per scope, zero for givens and -1 for misses."""
        self._check_depth(fuel)
        if not self._optional or len(masks) % len(self._optional):
            raise ValueError("expected complete rows of independent, distinct optional inputs")
        result = array("q", [0]) * (len(masks) // len(self._optional))
        self._kernel.prefixes(self._generations, self._given, self._optional, masks, self._outputs,
                              self._ends, self._inputs, self._targets[goal], fuel, result)
        return result

    def scoped_depths(self, masks: bytes | bytearray | memoryview, goal: TypeId, *,
                      fuel: int = 8) -> array[int]:
        """First feasible depth per input mask, or zero for unreachable.

        Mask layout and independence requirements match scoped_prices.
        """
        self._check_depth(fuel)
        if not self._optional or len(masks) % len(self._optional):
            raise ValueError("expected complete rows of independent, distinct optional inputs")
        result = array("q", [0]) * (len(masks) // len(self._optional))
        self._depths(self._given, self._optional, masks, self._outputs, self._ends,
                     self._inputs, self._targets[goal], fuel, result)
        return result

    def scoped_prices(self, masks: bytes | bytearray | memoryview, lengths: Sequence[int],
                      goal: TypeId, *, fuel: int = 8, packed: bool = False) -> array[float]:
        """Price a stream of subsets of the installed inputs in a single native call.

        By default each row has one byte (0 or 1) per installed input.
        With packed=True, input i occupies bit i % 8 of byte i // 8.
        Each row starts on a byte boundary with unused high bits zero.
        A missing plan costs -1. Requires distinct nonempty inputs, no maps
        or position requirements and no slot sharing the root scope.
        """
        self._check_scopes(fuel)
        result = array("d", [0.]) * len(lengths)
        price = self._kernel.scoped_packed if packed else self._scoped
        price(self._given, self._optional, masks, self._outputs, self._splits,
              self._ends, self._inputs, self._prices, self._fixed, self._rates,
              lengths, fuel, sys.version_info >= (3, 12), self._targets[goal], result)
        return result

    def _check_scopes(self, fuel: int) -> None:
        self._check_priced()
        self._check_depth(fuel)
        if not self._optional:
            raise ValueError("expected independent, distinct optional inputs")

    def bind_scoped_prices(self, masks: bytes | bytearray | memoryview, lengths: Sequence[int],
                           goal: TypeId, *, fuel: int = 8, packed: bool = False) -> Callable[[], memoryview]:
        """Bind a fixed-size input stream and reuse its price storage.

        Update masks and lengths in place between calls. Each call checks the
        current buffers and returns a read-only view valid until the next
        attempt, including one that fails. Copy prices to keep a snapshot.
        """
        self._check_scopes(fuel)
        result = array("d", [0.]) * len(lengths)
        borrowed = memoryview(result).toreadonly()
        price = self._kernel.scoped_packed if packed else self._scoped
        search = partial(price, self._given, self._optional, masks, self._outputs, self._splits,
                         self._ends, self._inputs, self._prices, self._fixed, self._rates,
                         lengths, fuel, sys.version_info >= (3, 12), self._targets[goal], result)

        def refresh() -> memoryview:
            search()
            return borrowed[:]

        return refresh

    @cached_property
    def _risk_layout(self) -> tuple[tuple[Module, ...], array[int]]:
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("risk pricing requires the native planning extension")
        if self._scoped_graph is not None:
            modules = self._scoped_graph.modules
            origins, records = self._declarations, array("q")
        elif self._joined is None:
            modules = (self._ground_modules if self._ground_modules is not None else
                       tuple(item.module for item in self._instances))
            origins, records = self._declarations, array("q")
        else:
            modules = self._joined.modules
            origins, records = self._joined.origins, self._joined.records
        first: dict[int, int] = {}
        identities = array("q", (first.setdefault(id(m), i) for i, m in enumerate(modules)))
        columns = array("q", [0]) * len(self._outputs)
        active = kernel.risk_columns(identities, origins, records, self._origins, columns)
        return tuple(modules[i] for i in active), columns

    @property
    def risk_modules(self) -> tuple[Module, ...]:
        """Distinct modules represented by rules, in rate-column order."""
        return self._risk_layout[0]

    @cached_property
    def _risk_references(self) -> tuple[str, ...]:
        return tuple(module.manifest.ref for module in self.risk_modules)

    def pack_risk_rates(self, rows: Sequence[Mapping[str, float]]) -> array[float]:
        """Pack per-length mappings into the columns used by risk_prices and refresh.

        Each active module reference must be present. Use -1 for unknown
        bounds. Pricing validates the numeric bounds before using them.
        """
        references = self._risk_references
        if not references:
            return array("d")
        records = tuple(rows)
        rates = array("d", [0.]) * (len(records) * len(references))
        if not self._kernel.pack_risk_rates(records, references, rates):
            raise ValueError("risk rows must match the installed module columns")
        return rates

    def risk_prices(self, lengths: Sequence[int], goal: TypeId, rates: Sequence[float], *,
                    fuel: int = 8, max_error: float = float("inf"),
                    max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> RiskPrices:
        """Price one row of module bounds per length, in risk_modules order.

        Supply flat row-major rates. Use -1 for an unknown bound. The
        workspace retains only the prices and is reusable via refresh.
        """
        self._check_priced()
        self._check_depth(fuel)
        return RiskPrices(self, lengths, goal, rates, fuel, max_error, max_workspace_bytes)

    def frontiers(self, lengths: Sequence[int], goal: TypeId,
                  errors: Mapping[str, float] | Callable[[Module], float | None], *,
                  fuel: int = 8, max_error: float = float("inf"),
                  max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> Frontiers:
        """Snapshot additive error rates and solve a batch of cost/risk queries."""
        self._check_priced()
        self._check_depth(fuel)
        return Frontiers(self, lengths, goal, errors, fuel, max_error, max_workspace_bytes)

    def minimum(self, goal: TypeId, length: int, *, fuel: int = 8) -> tuple[Plan, float] | None:
        """Solve and extract one goal in one native call."""
        self._check_priced()
        self._check_depth(fuel)
        target = self._offset + self._targets[goal]
        costs = array("d", [0.]) * self._width
        choices = array("q", [0]) * (self._width * fuel)
        records = self._kernel.minimum(
            self._schedule, self._given, self._outputs, self._splits, self._ends, self._inputs,
            self._prices, self._fixed, self._rates, target, length, fuel,
            sys.version_info >= (3, 12), costs, choices)
        if not records:
            return None
        return self._materialize(records)[0][1], costs[target]

    def solve(self, lengths: Sequence[int], *, fuel: int = 8, retain_plans: bool = True) -> Plans:
        """Compute all goals in one call. Set retain_plans=False for costs only."""
        self._check_priced()
        self._check_depth(fuel)
        costs = array("d", [0.]) * (self._width * len(lengths))
        choices = array("q", [0]) * (len(costs) * fuel) if retain_plans else array("q")
        plans = Plans(self, fuel, costs, choices, retain_plans)
        plans.refresh(lengths)
        return plans


@dataclass(slots=True)
class Plans:
    """Compact native decisions. Materialize a Python plan only for inspection."""

    _library: GroundPlanner
    _fuel: int
    _costs: array[float]
    _choices: array[int]
    _retain_plans: bool
    _valid: bool = False

    def refresh(self, lengths: Sequence[int]) -> None:
        """Replace this batch in place. Failed updates invalidate both tables."""
        self._valid = False
        p = self._library
        p._solve(p._given, p._outputs, p._splits, p._ends, p._inputs,
                 p._prices, p._fixed, p._rates, lengths, self._fuel,
                 sys.version_info >= (3, 12), self._costs, self._choices)
        self._valid = True

    def costs(self, goal: TypeId) -> memoryview:
        """Borrow costs in query order. Unreachable goals have price -1."""
        if not self._valid:
            raise RuntimeError("invalid planning batch")
        start = self._library._offset + self._library._targets[goal]
        return memoryview(self._costs)[start::self._library._width].toreadonly()

    def cost(self, query: int, goal: TypeId) -> float | None:
        if not self._valid:
            raise RuntimeError("invalid planning batch")
        library = self._library
        if not 0 <= query < len(self._costs) // library._width:
            raise IndexError(query)
        cost = self._costs[query * library._width + library._offset + library._targets[goal]]
        return None if cost < 0 else cost

    def result(self, query: int, goal: TypeId) -> tuple[Plan, float] | None:
        if not self._retain_plans:
            raise RuntimeError("cost-only batch has no plan trees")
        cost = self.cost(query, goal)
        if cost is None:
            return None
        library = self._library
        target = library._offset + library._targets[goal]
        floor = query * self._fuel * library._width
        root = floor + (self._fuel - 1) * library._width + target
        records = library._extract(library._given, library._outputs, library._ends,
                                   library._inputs, self._choices, (), (), (), floor, root, target)
        return library._materialize(records)[0][1], cost


class _FrontierBatch:
    _search: Callable[..., object]
    _roots_arg: tuple[array[int], ...]

    def __init__(self, planner: GroundPlanner, lengths: Sequence[int], goal: TypeId,
                 fuel: int, limit: float, budget: int, *, retain: bool) -> None:
        if fuel < 0 or not limit >= 0 or not 0 <= budget <= sys.maxsize:
            raise ValueError("invalid fuel, risk limit or workspace budget")
        self._library = planner
        self._goal = planner._offset + planner._targets[goal]
        self._fuel = fuel
        self._limit = limit
        self._kernel = native.load("planning")
        if self._kernel is None:
            raise RuntimeError("frontiers require the native planning extension")
        if any(getattr(m, "assess", None) is not None for m in planner.risk_modules):
            raise ValueError("native frontiers require additive slot errors")
        capacity = len(lengths) if retain else min(1, len(lengths))
        self._best = array("d", [0.]) * len(lengths)
        # Five 8-byte columns and two child indices per reserved node on
        # average. The edge pool is shared by rules of arbitrary arity.
        self._maximum = budget // 56
        self._reserve(min(self._maximum, capacity * planner._width * fuel))
        self._valid = False

    def _reserve(self, nodes: int) -> None:
        self._costs = array("d", [0.]) * nodes
        self._risks = array("d", [0.]) * nodes
        self._links = array("q", [0]) * nodes
        self._rules = array("q", [0]) * nodes
        self._starts = array("q", [0]) * nodes
        self._children = array("q", [0]) * (2 * nodes)

    def _run(self, lengths: Sequence[int], rates: Sequence[float]) -> None:
        self._valid = False
        p = self._library
        kernel = self._kernel
        assert kernel is not None
        while True:
            try:
                self._search(p._given, p._outputs, p._splits, p._ends, p._inputs, p._prices,
                             p._fixed, p._rates, rates, lengths, self._fuel,
                             sys.version_info >= (3, 12), self._goal, self._limit, *self._roots_arg,
                             self._best, self._costs, self._risks, self._links, self._rules,
                             self._starts, self._children)
            except kernel.PlanningError as error:
                if error.code != 4:
                    raise
                if len(self._costs) >= self._maximum:
                    raise MemoryError("frontier exceeds max_workspace_bytes") from error
                self._reserve(min(self._maximum, max(1, len(self._costs) * 2)))
            else:
                self._valid = True
                return

    def prices(self) -> memoryview:
        """Borrow cheapest prices meeting max_error, with -1 for no match."""
        if not self._valid:
            raise RuntimeError("invalid frontier batch")
        return memoryview(self._best).toreadonly()

class RiskPrices(_FrontierBatch):
    """Reusable batch of risk-constrained prices with changing error rates."""

    def __init__(self, planner: GroundPlanner, lengths: Sequence[int], goal: TypeId,
                 rates: Sequence[float], fuel: int, limit: float, budget: int) -> None:
        super().__init__(planner, lengths, goal, fuel, limit, budget, retain=False)
        modules, columns = planner._risk_layout
        assert self._kernel is not None
        self._search = partial(self._kernel.risk_prices, columns, len(modules), planner._schedule)
        self._roots_arg = ()
        self.refresh(lengths, rates)

    def refresh(self, lengths: Sequence[int], rates: Sequence[float]) -> None:
        """Replace prices for the same batch size, invalidating them on failure."""
        self._run(lengths, rates)


class Frontiers(_FrontierBatch):
    """Reusable native Pareto decisions for one goal and risk threshold."""

    def __init__(self, planner: GroundPlanner, lengths: Sequence[int], goal: TypeId,
                 errors: Mapping[str, float] | Callable[[Module], float | None],
                 fuel: int, limit: float, budget: int) -> None:
        super().__init__(planner, lengths, goal, fuel, limit, budget, retain=True)
        modules, columns = planner._risk_layout
        bounds = array("d")
        for module in modules:
            rate = errors(module) if callable(errors) else errors.get(module.manifest.ref, 0.)
            if rate is not None and not _nonnegative(rate):
                raise ValueError("expected finite nonnegative error rates")
            bounds.append(-1. if rate is None else rate)
        self._errors = array("d", [0.]) * len(columns)
        assert self._kernel is not None
        self._kernel.risk_project(columns, bounds, self._errors)
        self._search = planner._pareto
        self._roots = array("q", [0]) * len(lengths)
        self._roots_arg = (self._roots,)
        self.refresh(lengths)

    def refresh(self, lengths: Sequence[int]) -> None:
        """Replace the batch. Grow the decision buffers on demand within budget."""
        self._run(lengths, self._errors)

    def result(self, query: int) -> list[Option]:
        """Materialize every non-dominated choice, including those above the limit."""
        from nca.optimize import Option

        if not self._valid:
            raise RuntimeError("invalid frontier batch")
        if not 0 <= query < len(self._roots):
            raise IndexError(query)
        if self._roots[query] < 0:
            return []
        p = self._library
        records = p._extract(p._given, p._outputs, p._ends, p._inputs, self._rules,
                             self._starts, self._children, self._links, -1, self._roots[query],
                             self._goal)
        return [Option(plan, self._costs[node], self._risks[node])
                for node, plan in p._materialize(records)]
