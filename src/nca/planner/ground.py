"""Ground minimum-cost problems for the standalone Elisa planner."""

from __future__ import annotations

import sys
from array import array
from collections.abc import Sequence
from dataclasses import dataclass

from nca import native
from nca.abi import Calls, Module, TypeId, elem_type, parse_type, type_variables
from nca.planner.terms import Apply, Given, Map, Plan

DEFAULT_EXPANSION_BYTES = 64 * 1024 * 1024
"""Additional packed graph storage for required input positions."""


def _nonnegative(value: float) -> bool:
    return isinstance(value, (int, float)) and 0 <= value <= sys.float_info.max


def supported(modules: Sequence[Module], expected: bool) -> bool:
    """Require instantiated types and complete, nonnegative prices."""
    for module in modules:
        m = module.manifest
        calls = m.expected_calls if expected and m.expected_calls is not None else m.calls
        if (m.contract.variables or not _nonnegative(m.cost)
                or len(calls) != len(m.contract.slots)
                or any(not _nonnegative(c.fixed) or not _nonnegative(c.per_element) for c in calls)):
            return False
    return True


@dataclass(frozen=True, slots=True)
class _Production:
    module: Module | None
    element: TypeId | None
    children: tuple[int, ...]
    slots: int


class GroundPlanner:
    """Install ground rules once. Each vertex names a type in an input scope.

    Rebuild the snapshot after registration or manifest changes. Include
    additional sequence targets in goals if absent from the library and inputs.
    """

    def __init__(self, modules: Sequence[Module], available: Sequence[TypeId], *,
                 goals: Sequence[TypeId] = (), expected: bool = False,
                 required: frozenset[int] = frozenset(),
                 max_expansion_bytes: int = DEFAULT_EXPANSION_BYTES) -> None:
        if not supported(modules, expected):
            raise ValueError("expected ground contracts with complete nonnegative costs")
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("ground planning requires the native planning extension")
        self._solve = kernel.solve
        root = tuple(available)
        if any(not 0 <= i < len(root) for i in required):
            raise ValueError("required position outside available inputs")
        if not 0 <= max_expansion_bytes <= sys.maxsize:
            raise ValueError("invalid expansion budget")
        scopes = dict.fromkeys([root, *(inputs for m in modules
                                       for inputs, _ in m.manifest.contract.slots)])
        outputs = tuple(m.manifest.contract.output for m in modules)
        types = dict.fromkeys((*root, *goals, *outputs))
        for module in modules:
            contract = module.manifest.contract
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
        self._rules: list[_Production] = []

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
            for module in modules:
                m = module.manifest
                contract = m.contract
                fills = tuple(vertex(inputs, out) for inputs, out in contract.slots)
                args = tuple(vertex(scope, arg) for arg in contract.inputs)
                calls = m.expected_calls if expected and m.expected_calls is not None else m.calls
                register(vertex(scope, contract.output),
                         _Production(module, None, fills + args, len(fills)), m.cost, calls)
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
                extra = kernel.size(len(types), len(ordered), self._outputs, self._splits,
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
            self._offset = kernel.expand(len(types), vertices, base, self._given, self._outputs,
                                         self._splits, self._ends, self._inputs, self._prices,
                                         self._fixed, self._rates, self._origins)
            self._width = len(self._given)

    def solve(self, lengths: Sequence[int], *, fuel: int = 8, retain_plans: bool = True) -> Plans:
        """Compute all goals in one call. Set retain_plans=False for costs only."""
        if fuel < 0:
            raise ValueError("fuel must be nonnegative")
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
                position = None
                if node >= library._base_width:
                    subset = (node - library._base_width) // len(library._names) + 1
                    position = library._positions[subset.bit_length() - 1]
                built[key] = Given(library._names[node % len(library._names)], position)
                continue
            if index < len(library._rules):
                rule = library._rules[index]
                vertices: Sequence[int] = rule.children
            else:
                rule = library._rules[library._origins[index - len(library._rules)]]
                vertices = library._inputs[library._ends[index - 1]:library._ends[index]]
            children = [(depth - 1, child) for child in vertices]
            missing = [child for child in children if child not in built]
            if missing:
                pending.extend(missing)
                continue
            values = tuple(built[child] for child in children)
            if rule.module is None:
                assert rule.element is not None
                built[key] = Map(rule.element, values[0], values[1])
            else:
                built[key] = Apply(rule.module, values[rule.slots:], values[:rule.slots])
        return built[root], cost
