"""Forward grounding installed in Elisa: the scoped graph of THEORY §2.19 in one call.

Elisa grounds the declarations scope by scope, numbers the types and scopes, packs the
templates and copies them into every scope. Python keeps the columns and decodes a type or
an instance only when a plan names it.
"""

from __future__ import annotations

from array import array
from collections.abc import Mapping, Sequence
from types import ModuleType

from nca.abi import Binding, Manifest, Module, TypeId, parse_type

from nca.planner.specialize import Instance, UnsupportedContract, _decode, _immutable_charges, _immutable_pattern, _Program

# Grounding words and graph cells that sufficed for an earlier request: later ones start there.
_capacity_hint = (0, 0)
# Prepared libraries by the identities of their modules and manifests, newest last.
_programs: dict[tuple[tuple[int, int], ...], _Library] = {}
_PROGRAM_CACHE = 32


class _Library:
    """A library's patterns in the native encoding, prepared once."""

    def __init__(self, modules: Sequence[Module], manifests: tuple[Manifest, ...]) -> None:
        program = _Program()
        slot_inputs, slot_input_ends = array("q"), array("q")
        slot_targets, slot_target_ends, rule_slots = array("q"), array("q"), array("q")
        for manifest in manifests:
            contract = manifest.contract
            program.register((contract.output, *contract.inputs), forward=True)
            numbers = {name: -1 - index for index, name in enumerate(program.names[-1])}
            for inputs, target in contract.slots:
                for slot_input in inputs:
                    program.encode(slot_inputs, parse_type(slot_input), numbers)
                slot_input_ends.append(len(slot_inputs))
                program.encode(slot_targets, parse_type(target), numbers)
                slot_target_ends.append(len(slot_targets))
            if len(numbers) != len(program.names[-1]):
                raise UnsupportedContract("slot variables must occur in the inputs")
            rule_slots.append(len(slot_input_ends))
        self.modules = tuple(modules)
        self.manifests = manifests
        self.program = program
        self.slots = (slot_inputs, slot_input_ends, slot_targets, slot_target_ends, rule_slots)
        self._words: dict[TypeId, array[int]] = {}
        self._catalog: tuple[tuple[str, int], ...] = ()
        self._arities = array("q")
        self._charges: dict[bool, tuple[array[float], array[float], array[float]]] = {}

    def words(self, types: Sequence[TypeId]) -> array[int]:
        """The ground types back to back, each encoded once."""
        encoded = array("q")
        for name in types:
            words = self._words.get(name)
            if words is None:
                words = array("q")
                self.program.encode(words, parse_type(name), {})
                self._words[name] = words
            encoded.extend(words)
        return encoded

    @property
    def program_catalog(self) -> tuple[tuple[str, int], ...]:
        """Every constructor so far: encoding a request's types may add some."""
        if len(self._catalog) != len(self.program.constructors):
            self._catalog = tuple(self.program.constructors)
            self._arities = array("q", (arity for _, arity in self._catalog))
        return self._catalog

    @property
    def sequence(self) -> int:
        """The sequence constructor, which a request's types may be the first to name."""
        return self.program.constructors.get(("seq", 1), -1)

    @property
    def arities(self) -> array[int]:
        self.program_catalog
        return self._arities

    def charges(self, priced: bool, expected: bool) -> tuple[array[float], array[float], array[float]]:
        """Each rule's price and each slot's charges, or nothing for an unpriced library."""
        if not priced:
            return array("d"), array("d"), array("d")
        found = self._charges.get(expected)
        if found is not None:
            return found
        costs, fixed, rates = array("d"), array("d"), array("d")
        for manifest in self.manifests:
            costs.append(manifest.cost)
            calls = (manifest.expected_calls if expected and manifest.expected_calls is not None
                     else manifest.calls)
            fixed.extend(call.fixed for call in calls)
            rates.extend(call.per_element for call in calls)
        charges = (costs, fixed, rates)
        if all(_immutable_charges(m, expected) for m in self.manifests):
            self._charges[expected] = charges
        return charges


def _library(modules: Sequence[Module]) -> _Library:
    manifests = tuple(module.manifest for module in modules)
    key = tuple((id(module), id(manifest)) for module, manifest in zip(modules, manifests, strict=True))
    library = _programs.pop(key, None)
    if library is None:
        library = _Library(modules, manifests)
        if not all(type(m) is Manifest and _immutable_pattern(m.contract) for m in manifests):
            return library
    _programs[key] = library
    if len(_programs) > _PROGRAM_CACHE:
        del _programs[next(iter(_programs))]
    return library


class _TypeNames(Sequence[TypeId]):
    """The installed types, decoded on first use."""

    def __init__(self, graph: ScopedGraph) -> None:
        self._graph = graph
        self._decoded: dict[int, TypeId] = {}

    def __len__(self) -> int:
        return self._graph.types

    def __getitem__(self, index: int) -> TypeId:  # type: ignore[override]
        if index < 0:
            index += self._graph.types
        if not 0 <= index < self._graph.types:
            raise IndexError(index)
        name = self._decoded.get(index)
        if name is None:
            graph, layout = self._graph, self._graph.layout
            name = _decode(graph.library.program_catalog, layout,
                           graph.types + 1 + layout[index], graph.types + 1 + layout[index + 1])
            self._decoded[index] = name
        return name


class _Instances(Sequence[Instance]):
    """The installed instances, decoded on first use."""

    def __init__(self, graph: ScopedGraph) -> None:
        self._graph = graph
        self._decoded: dict[int, Instance] = {}

    def __len__(self) -> int:
        return self._graph.instances

    def __getitem__(self, index: int) -> Instance:  # type: ignore[override]
        if not 0 <= index < self._graph.instances:
            raise IndexError(index)
        found = self._decoded.get(index)
        if found is None:
            graph = self._graph
            rule = graph.layout[graph.instance_at + graph.instances + index] - 1
            module = graph.library.modules[rule]
            binding = graph.binding(graph.layout[graph.instance_at + index], rule)
            found = Instance(module, graph.library.manifests[rule].contract.instance(binding), rule + 1, binding)
            self._decoded[index] = found
        return found


class ScopedGraph:
    """The scoped graph Elisa installed for one request, with its numbering."""

    def __init__(self, library: _Library, sizes: Mapping[str, int], goals: int, grounded: array[int],
                 layout: array[int], given: bytearray, columns: tuple[array[int], ...],
                 charges: tuple[array[float], ...]) -> None:
        self.library = library
        self.types, self.scopes = sizes["types"], sizes["scopes"]
        self.instances, self.rules, self.ports = sizes["instances"], sizes["rules"], sizes["ports"]
        self.repeated_supplied = bool(sizes["repeated_supplied"])
        self.independent = bool(sizes["independent"])
        self.grounded, self.layout, self.given = grounded, layout, given
        self.origins, self.outputs, self.splits, self.ends, self.inputs = columns
        self.prices, self.fixed, self.rates = charges
        self.goal_at = self.types + 1 + sizes["type_words"]
        self.instance_at = self.goal_at + goals
        self.scope_at = self.instance_at + 2 * self.instances
        self.given_at = self.scope_at + self.scopes
        self.names: Sequence[TypeId] = _TypeNames(self)
        self.installed: Sequence[Instance] = _Instances(self)

    def binding(self, start: int, rule: int) -> Binding:
        """The binding of the instance found at `start` in the grounded words."""
        catalog, grounded = self.library.program_catalog, self.grounded
        position, bound = start + 2, []
        for name in self.library.program.names[rule]:
            end = position + 1 + grounded[position]
            bound.append((name, _decode(catalog, grounded, position + 1, end)))
            position = end
        return tuple(sorted(bound))

    @property
    def goal_types(self) -> array[int]:
        return self.layout[self.goal_at:self.instance_at]

    @property
    def given_types(self) -> array[int]:
        """The givens' types, one per given, as the root scope holds them."""
        return self.layout[self.given_at:self.given_at + self.layout[self.scope_at]]

    @property
    def generations(self) -> array[int]:
        """Each instance's registration, counted from one."""
        return self.layout[self.instance_at + self.instances:self.scope_at]

    @property
    def scope_givens(self) -> tuple[array[int], array[int]]:
        """Each scope's end among the givens, and the givens as absolute vertices."""
        return (self.layout[self.scope_at:self.given_at],
                self.layout[self.given_at:self.given_at + self.layout[self.given_at - 1]])

    @property
    def modules(self) -> tuple[Module, ...]:
        """Each instance's module, without decoding its binding."""
        return tuple(self.library.modules[generation - 1] for generation in self.generations)


def install_scopes(kernel: ModuleType, modules: Sequence[Module], available: Sequence[TypeId],
                   goals: Sequence[TypeId], fuel: int, budget: int, *, priced: bool,
                   expected: bool) -> ScopedGraph:
    """Ground every scope and install the scoped graph in one native call (THEORY §2.19).

    The grounding words share `budget` (three arrays of eight-byte words); each graph column
    holds at most `budget` bytes."""
    global _capacity_hint
    library = _library(modules)
    program = library.program
    seeds, targets = library.words(available), library.words(goals)
    charges = library.charges(priced, expected)
    most_words, most_cells = budget // 24, budget // 8
    start = 8 * (len(program.tokens) + len(seeds) + len(targets))
    words = min(most_words, max(_capacity_hint[0], start))
    cells = min(most_cells, max(_capacity_hint[1], start))
    while True:
        pool, records, grounded, layout = (array("q", [0]) * words for _ in range(4))
        origins, outputs, splits, ends, inputs = (array("q", [0]) * cells for _ in range(5))
        prices, fixed, rates = (array("d", [0.]) * cells for _ in range(3))
        given = bytearray(cells)
        try:
            sizes = kernel.install_scoped(
                library.arities, program.tokens, program.ends, *library.slots, library.sequence,
                seeds, targets, fuel, *charges, pool, records, grounded, given, origins, outputs,
                splits, ends, inputs, prices, fixed, rates, layout)
        except kernel.PlanningError as error:
            if error.code != 4:
                raise
            if words >= most_words and cells >= most_cells:
                raise MemoryError("slot scopes exceed max_specialization_bytes") from error
            words, cells = min(most_words, 2 * words), min(most_cells, 2 * cells)
        else:
            _capacity_hint = (max(_capacity_hint[0], words), max(_capacity_hint[1], cells))
            break
    rules, ports = sizes["rules"], sizes["ports"]
    for column in (origins, outputs, splits, ends, prices):
        del column[rules:]
    for column in (inputs, fixed, rates):
        del column[ports:]
    del given[sizes["types"] * sizes["scopes"]:]
    return ScopedGraph(library, sizes, len(goals), grounded, layout, given,
                       (origins, outputs, splits, ends, inputs), (prices, fixed, rates))
