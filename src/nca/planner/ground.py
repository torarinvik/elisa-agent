"""Ground minimum-cost and Pareto problems for the standalone Elisa planner."""

from __future__ import annotations

import sys
from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from typing import TYPE_CHECKING

from nca import native
from nca.abi import Binding, Calls, Module, TypeId, elem_type, parse_type, type_variables
from nca.planner.specialize import (
    DEFAULT_SPECIALIZATION_BYTES,
    Instance,
    JoinedGraph,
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


def _nonnegative(value: float) -> bool:
    return isinstance(value, (int, float)) and 0 <= value <= sys.float_info.max


def supported(modules: Sequence[Module], expected: bool, available: Sequence[TypeId],
              goals: Sequence[TypeId]) -> bool:
    """Require native specialization and complete, nonnegative prices."""
    for module in modules:
        m = module.manifest
        calls = m.expected_calls if expected and m.expected_calls is not None else m.calls
        if (not _nonnegative(m.cost)
                or len(calls) != len(m.contract.slots)
                or any(not _nonnegative(c.fixed) or not _nonnegative(c.per_element) for c in calls)):
            return False
    return (not any(m.manifest.contract.variables for m in modules)
            or supported_instances(modules, available, goals))


@dataclass(frozen=True, slots=True)
class _Production:
    module: Module | None
    element: TypeId | None
    children: tuple[int, ...]
    slots: int
    binding: Binding = ()

    def build(self, values: tuple[Plan, ...]) -> Plan:
        if self.module is None:
            assert self.element is not None
            return Map(self.element, values[0], values[1])
        return Apply(self.module, values[self.slots:], values[:self.slots], self.binding)


class GroundPlanner:
    """Install ground rules once. Each vertex names a type in an input scope.

    Rebuild the snapshot after registration or manifest changes. Include
    additional sequence targets in goals if absent from the library and inputs.
    """

    _names: tuple[TypeId, ...]
    _targets: dict[TypeId, int]
    _width: int
    _given: bytearray
    _optional: array[int] | None
    _outputs: array[int]
    _splits: array[int]
    _ends: array[int]
    _inputs: array[int]
    _prices: array[float]
    _fixed: array[float]
    _rates: array[float]

    def __init__(self, modules: Sequence[Module], available: Sequence[TypeId], *,
                 goals: Sequence[TypeId] = (), expected: bool = False,
                 required: frozenset[int] = frozenset(),
                 max_expansion_bytes: int = DEFAULT_EXPANSION_BYTES,
                 specialization_fuel: int | None = None,
                 max_specialization_bytes: int = DEFAULT_SPECIALIZATION_BYTES) -> None:
        if not supported(modules, expected, available, goals):
            raise ValueError("expected ground, output-determined or finite single-scope contracts "
                             "with complete nonnegative costs")
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("ground planning requires the native planning extension")
        self._solve = kernel.solve
        self._pareto = kernel.pareto
        self._scoped = kernel.scoped
        root = tuple(available)
        if any(not 0 <= i < len(root) for i in required):
            raise ValueError("required position outside available inputs")
        if not 0 <= max_expansion_bytes <= sys.maxsize:
            raise ValueError("invalid expansion budget")
        self._depth_limit: int | None = None
        if any(m.manifest.contract.variables for m in modules):
            if specialization_fuel is None or not goals:
                raise ValueError("provide ground goals and specialization_fuel for generic contracts")
            if any(type_variables(parse_type(t)) for t in (*root, *goals)):
                raise ValueError("expected ground goals and inputs")
            self._depth_limit = specialization_fuel
            instances = specialize(kernel, modules, root, goals, specialization_fuel,
                                   max_specialization_bytes)
        else:
            instances = [Instance(m, m.manifest.contract) for m in modules]
        self._rules: list[_Production] = []
        self._joined: JoinedGraph | None = None
        if isinstance(instances, JoinedGraph):
            self._install_joined(instances, root, goals, required)
        else:
            self._install_instances(instances, root, goals, required, expected)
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
                extra = kernel.size(len(self._names), len(ordered), self._outputs, self._splits,
                                    self._ends, max_expansion_bytes)
            except kernel.PlanningError as error:
                if error.code == 4:
                    raise MemoryError("required positions exceed max_expansion_bytes") from error
                raise
            self._given.extend(bytes(extra["vertices"]))
            for indices in (self._outputs, self._splits, self._ends, self._origins):
                indices.extend(array("q", [0]) * extra["rules"])
            self._prices.extend(array("d", [0.]) * extra["rules"])
            self._inputs.extend(array("q", [0]) * extra["ports"])
            for coefficients in (self._fixed, self._rates):
                coefficients.extend(array("d", [0.]) * extra["ports"])
            self._offset = kernel.expand(len(self._names), vertices, base, self._given, self._outputs,
                                         self._splits, self._ends, self._inputs, self._prices,
                                         self._fixed, self._rates, self._origins)
            self._width = len(self._given)

        if (self._joined is not None and self._base_rules and self._depth_limit
                and self._joined.needs_order(root)):
            # Each strict step adds at least one reachable vertex. Allow
            # another step for earlier producers to fire after saturation.
            rows = min(self._depth_limit, self._base_width + 2)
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

        if self._depth_limit is not None:
            # Other vertices may be discovered too late for a root-depth solve.
            self._targets = {goal: self._targets[goal] for goal in goals}

    def _install_joined(self, graph: JoinedGraph, root: tuple[TypeId, ...],
                        goals: Sequence[TypeId], required: frozenset[int]) -> None:
        # Native vertices follow first occurrence, givens before outputs.
        # Goals outside the pool have no producers and stay unreachable.
        types = dict.fromkeys(root)
        given = len(types)
        types.update(dict.fromkeys(m.manifest.contract.output for m in graph.modules))
        if len(types) != graph.vertices:
            raise RuntimeError("inconsistent native vertex catalog")
        types.update(dict.fromkeys(goals))
        self._names = tuple(types)
        self._targets = {name: i for i, name in enumerate(types)}
        self._width = len(types)
        self._given = bytearray([1]) * given + bytearray(self._width - given)
        self._optional = array("q", range(given)) if not required and given == len(root) else None
        self._joined = graph
        self._outputs = graph.outputs
        self._ends = graph.limits
        self._splits = array("q", [0]) + self._ends[:-1] if self._ends else array("q")
        self._inputs = graph.inputs
        self._prices = graph.prices
        self._fixed = array("d", [0.]) * len(self._inputs)
        self._rates = array("d", [0.]) * len(self._inputs)

    def _install_instances(self, instances: Sequence[Instance], root: tuple[TypeId, ...],
                           goals: Sequence[TypeId], required: frozenset[int], expected: bool) -> None:
        scopes = dict.fromkeys([root, *(inputs for item in instances
                                       for inputs, _ in item.contract.slots)])
        outputs = tuple(item.contract.output for item in instances)
        types = dict.fromkeys((*root, *goals, *outputs))
        for item in instances:
            contract = item.contract
            types.update(dict.fromkeys(contract.inputs))
            for inputs, target in contract.slots:
                types.update(dict.fromkeys((*inputs, target)))
        for name in tuple(types):
            if type_variables(parse_type(name)):
                raise ValueError("expected ground types")
            while (element := elem_type(name)) is not None:
                types[element] = None
                scopes[(element,)] = None
                name = element
        if not types:
            raise ValueError("include at least one goal or registered type")
        self._names = tuple(types)
        self._targets = {name: i for i, name in enumerate(types)}
        self._width = len(scopes) * len(types)
        bases = {scope: i * len(types) for i, scope in enumerate(scopes)}

        def vertex(scope: tuple[TypeId, ...], name: TypeId) -> int:
            return bases[scope] + self._targets[name]

        self._given = bytearray(self._width)
        self._outputs = array("q")
        self._splits = array("q")
        self._ends = array("q")
        self._inputs = array("q")
        self._prices = array("d")
        self._fixed = array("d")
        self._rates = array("d")

        def register(target: int, rule: _Production, price: float, calls: tuple[Calls, ...]) -> None:
            self._outputs.append(target)
            self._prices.append(price)
            self._rules.append(rule)
            self._splits.append(len(self._inputs) + rule.slots)
            self._inputs.extend(rule.children)
            self._ends.append(len(self._inputs))
            for call in calls:
                self._fixed.append(call.fixed)
                self._rates.append(call.per_element)
            for _ in range(rule.slots, len(rule.children)):
                self._fixed.append(0.)
                self._rates.append(0.)

        for scope in scopes:
            for name in scope:
                self._given[vertex(scope, name)] = 1
            for item in instances:
                m = item.module.manifest
                contract = item.contract
                fills = tuple(vertex(inputs, out) for inputs, out in contract.slots)
                args = tuple(vertex(scope, arg) for arg in contract.inputs)
                calls = m.expected_calls if expected and m.expected_calls is not None else m.calls
                register(vertex(scope, contract.output),
                         _Production(item.module, None, fills + args, len(fills), item.binding), m.cost, calls)
            # Map sources follow available inputs, then registration order.
            sources = dict.fromkeys((*scope, *outputs))
            for target in types:
                body = elem_type(target)
                if body is None:
                    continue
                for source in sources:
                    element = elem_type(source)
                    if element is not None:
                        pair = vertex((element,), body), vertex(scope, source)
                        register(vertex(scope, target), _Production(None, element, pair, 1),
                                 0., (Calls(per_element=1.),))

        # A root shared with a slot or a map body must retain its fixed
        # givens. Map source discovery may itself depend on availability.
        independent = (not required and len(set(root)) == len(root)
                       and all(elem_type(t) is None for t in types)
                       and all(args != root for item in instances
                               for args, _ in item.contract.slots))
        self._optional = array("q", (self._targets[t] for t in root)) if independent else None

    def _check_depth(self, fuel: int) -> None:
        if fuel < 0:
            raise ValueError("fuel must be nonnegative")
        if self._depth_limit is not None and fuel > self._depth_limit:
            raise ValueError("fuel exceeds specialization_fuel")

    def _given_plan(self, node: int) -> Given:
        position = None
        if node >= self._base_width:
            subset = (node - self._base_width) // len(self._names) + 1
            position = self._positions[subset.bit_length() - 1]
        return Given(self._names[node % len(self._names)], position)

    def _production(self, index: int) -> _Production:
        if index >= self._base_rules:
            index = self._origins[index - self._base_rules]
        if self._joined is not None:
            children = tuple(self._inputs[self._splits[index]:self._ends[index]])
            return _Production(self._joined.module(index), None, children, 0,
                               self._joined.binding(index))
        return self._rules[index]

    def scoped_prices(self, masks: bytes | bytearray | memoryview, lengths: Sequence[int],
                      goal: TypeId, *, fuel: int = 8) -> array[float]:
        """Price a stream of subsets of the installed inputs in a single native call.

        Each row has one byte (0 or 1) per input in installation order.
        A missing plan costs -1. Requires distinct nonempty inputs, no maps
        or position requirements and no slot sharing the root scope.
        """
        self._check_depth(fuel)
        if not self._optional:
            raise ValueError("expected independent, distinct optional inputs")
        result = array("d", [0.]) * len(lengths)
        self._scoped(self._given, self._optional, masks, self._outputs, self._splits,
                     self._ends, self._inputs, self._prices, self._fixed, self._rates,
                     lengths, fuel, sys.version_info >= (3, 12), self._targets[goal], result)
        return result

    def frontiers(self, lengths: Sequence[int], goal: TypeId,
                  errors: Mapping[str, float] | Callable[[Module], float | None], *,
                  fuel: int = 8, max_error: float = float("inf"),
                  max_workspace_bytes: int = DEFAULT_FRONTIER_BYTES) -> Frontiers:
        """Snapshot additive error rates and solve a batch of cost/risk queries."""
        self._check_depth(fuel)
        return Frontiers(self, lengths, goal, errors, fuel, max_error, max_workspace_bytes)

    def solve(self, lengths: Sequence[int], *, fuel: int = 8, retain_plans: bool = True) -> Plans:
        """Compute all goals in one call. Set retain_plans=False for costs only."""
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
        width = library._width
        root = (self._fuel, library._offset + library._targets[goal])
        pending = [root]
        built: dict[tuple[int, int], Plan] = {}
        while pending:
            key = pending[-1]
            depth, node = key
            if key in built:
                pending.pop()
                continue
            index = self._choices[(query * self._fuel + depth - 1) * width + node]
            if index < 0:
                built[key] = library._given_plan(node)
                continue
            rule = library._production(index)
            vertices: Sequence[int] = rule.children
            if index >= library._base_rules:
                vertices = library._inputs[library._ends[index - 1]:library._ends[index]]
            children = [(depth - 1, child) for child in vertices]
            missing = [child for child in children if child not in built]
            if missing:
                pending.extend(missing)
                continue
            values = tuple(built[child] for child in children)
            built[key] = rule.build(values)
        return built[root], cost


class Frontiers:
    """Reusable native Pareto decisions for one goal and risk threshold."""

    def __init__(self, planner: GroundPlanner, lengths: Sequence[int], goal: TypeId,
                 errors: Mapping[str, float] | Callable[[Module], float | None],
                 fuel: int, limit: float, budget: int) -> None:
        if fuel < 0 or not limit >= 0 or not 0 <= budget <= sys.maxsize:
            raise ValueError("invalid fuel, risk limit or workspace budget")
        self._library = planner
        self._goal = planner._offset + planner._targets[goal]
        self._fuel = fuel
        self._limit = limit
        self._kernel = native.load("planning")
        if self._kernel is None:
            raise RuntimeError("frontiers require the native planning extension")
        self._errors = array("d")
        by_module: dict[int, float] = {}
        for index in range(planner._base_rules):
            module = (planner._joined.module(index) if planner._joined is not None
                      else planner._rules[index].module)
            if module is None:
                self._errors.append(0.)
                continue
            if id(module) not in by_module:
                if getattr(module, "assess", None) is not None:
                    raise ValueError("native frontiers require additive slot errors")
                rate = errors(module) if callable(errors) else errors.get(module.manifest.ref, 0.)
                if rate is not None and not _nonnegative(rate):
                    raise ValueError("expected finite nonnegative error rates")
                by_module[id(module)] = -1. if rate is None else rate
            self._errors.append(by_module[id(module)])
        self._errors.extend(self._errors[i] for i in planner._origins)
        self._roots = array("q", [0]) * len(lengths)
        self._best = array("d", [0.]) * len(lengths)
        # Five 8-byte columns and two child indices per reserved node on
        # average. The edge pool is shared by rules of arbitrary arity.
        self._maximum = budget // 56
        self._reserve(min(self._maximum, len(lengths) * planner._width * fuel))
        self.refresh(lengths)

    def _reserve(self, nodes: int) -> None:
        self._costs = array("d", [0.]) * nodes
        self._risks = array("d", [0.]) * nodes
        self._links = array("q", [0]) * nodes
        self._rules = array("q", [0]) * nodes
        self._starts = array("q", [0]) * nodes
        self._children = array("q", [0]) * (2 * nodes)

    def refresh(self, lengths: Sequence[int]) -> None:
        """Replace the batch. Grow the decision buffers on demand within budget."""
        self._valid = False
        p = self._library
        kernel = self._kernel
        assert kernel is not None
        while True:
            try:
                p._pareto(p._given, p._outputs, p._splits, p._ends, p._inputs, p._prices,
                          p._fixed, p._rates, self._errors, lengths, self._fuel,
                          sys.version_info >= (3, 12), self._goal, self._limit, self._roots,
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

    def result(self, query: int) -> list[Option]:
        """Materialize every non-dominated choice, including those above the limit."""
        from nca.optimize import Option

        if not self._valid:
            raise RuntimeError("invalid frontier batch")
        if not 0 <= query < len(self._roots):
            raise IndexError(query)
        built: dict[int, Plan] = {}
        options = []
        node = self._roots[query]
        while node >= 0:
            pending = [node]
            while pending:
                current = pending[-1]
                if current in built:
                    pending.pop()
                    continue
                rule = self._rules[current]
                if rule < 0:
                    built[current] = self._library._given_plan(-1 - rule)
                    continue
                production = self._library._production(rule)
                first = self._starts[current]
                children = self._children[first:first + len(production.children)]
                missing = [child for child in children if child not in built]
                if missing:
                    pending.extend(missing)
                    continue
                built[current] = production.build(tuple(built[child] for child in children))
            options.append(Option(built[node], self._costs[node], self._risks[node]))
            node = self._links[node]
        return options
