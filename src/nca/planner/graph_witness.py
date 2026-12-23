"""Plans in the words of the episodes kernel, which runs them over native experts.

A row lists a plan's nodes, each after its parts: the number of an expert, or -1 for an input or -2 for a map;
how many parts it has; the types its variables stand for, or its own type, each after the count of its words;
and the places of its parts in the list."""

from __future__ import annotations

from array import array
from collections.abc import Iterable, Sequence
from typing import Any

from nca.abi import Module, TypeId
from nca.planner.route_planner import RoutePlanner
from nca.planner.terms import Apply, Given, Plan, UnsupportedContract


class MapPlanner:
    """Plans batches of requests over one library for the episodes kernel.

    Register all types the caller may give or ask for. A request is three signed 64-bit words: where its types
    end in the batch's handles of given types, the handle of its goal, and its greatest depth. Its plan is the
    one that ``plan`` finds.
    """

    def __init__(self, modules: Sequence[Module], types: Iterable[TypeId]) -> None:
        self._planner = RoutePlanner.available(modules)
        self._kernel = self._planner.kernel
        self._places = {id(module): place for place, module in enumerate(modules)}
        self._variables = [tuple(sorted(module.manifest.contract.variables)) for module in modules]
        self._handles: dict[TypeId, int] = {}
        self._tokens: dict[TypeId, memoryview] = {}
        self._register(tuple(dict.fromkeys(types)))
        self._constructors = len(self._kernel.arities(self._planner.native))
        self._batch: Any = None

    def _register(self, types: Sequence[TypeId]) -> None:
        try:
            handles = self._kernel.type_numbers(self._planner.native, "\n".join(types).encode())
        except self._kernel.PlannerError as error:
            raise ValueError("planning requires canonical ground types") from error
        if len(handles) != len(types):
            raise ValueError("planning requires canonical ground types")
        rows = self._kernel.type_rows(self._planner.native, handles)
        words, starts = memoryview(array("q", rows["words"])).toreadonly(), [0, *rows["ends"]]
        self._handles.update(zip(types, handles))
        self._tokens.update(zip(types, [words[start:stop] for start, stop in zip(starts, starts[1:])]))

    def type_handle(self, kind: TypeId) -> int:
        """Return the handle for a type registered with this planner."""
        return self._handles[kind]

    def type_tokens(self, kind: TypeId) -> memoryview:
        """Borrow the words of a registered type."""
        return self._tokens[kind]

    def contract_columns(self) -> tuple[memoryview, memoryview, memoryview]:
        """How many arguments each constructor takes, the words of the contracts, and where each one ends."""
        rows = self._kernel.contract_rows(self._planner.native)
        arities = memoryview(array("q", self._kernel.arities(self._planner.native)))
        words, ends = memoryview(array("q", rows["words"])), memoryview(array("q", rows["ends"]))
        return arities.toreadonly(), words.toreadonly(), ends.toreadonly()

    def ground_tokens(self, kind: TypeId) -> memoryview:
        """The words of a type without variables whose constructors all occur in the library or the registered types."""
        if kind not in self._tokens:
            self._register([kind])
            if max(self._tokens[kind]) >= self._constructors:
                del self._handles[kind], self._tokens[kind]
                raise KeyError(kind)
        return self._tokens[kind]

    def run(self, givens: array[int] | memoryview, requests: array[int] | memoryview) -> memoryview:
        """Plan a batch and return all its rows, one after the other. A refused request refuses the batch."""
        self._batch = None
        try:
            self._batch = self._planner.asked(self._kernel.witnesses, givens, requests)
        except self._kernel.PlannerError as error:
            if error.variant == "Unsupported":
                raise UnsupportedContract("a row names an input by its type alone, so it cannot tell two apart") from error
            raise
        self._ends: memoryview = self._kernel.witness_ends(self._batch)
        self._words: memoryview = self._kernel.witness_words(self._batch)
        return self._words

    def _number(self, index: int) -> int:
        if self._batch is None:
            raise RuntimeError("run a batch before reading it")
        if not 0 <= index < len(self._ends):
            raise IndexError(index)
        return index

    def witness(self, index: int) -> memoryview:
        """The row of one request, empty where it has no plan. It stays as it is when another batch is run."""
        index = self._number(index)
        return self._words[self._ends[index - 1] if index else 0:self._ends[index]]

    def result(self, index: int) -> Plan | None:
        """The plan of one request."""
        index = self._number(index)
        plans = self._planner.decoded(self._kernel.witness_nodes(self._batch).tolist())
        return plans.get(self._kernel.witness_plans(self._batch)[index])

    def explicit(self, inputs: tuple[TypeId, ...], nodes: Sequence[Plan]) -> array[int]:
        """The row of a given plan, whose nodes come after their parts, with each use of a part of its own."""
        if len(self._places) != len(self._variables):
            raise ValueError("a plan's exact module must have one native implementation")
        encoded: array[int] = array("q")
        ordinals: dict[int, int] = {}
        for ordinal, node in enumerate(nodes):
            if isinstance(node, Given):
                if node.type_id not in inputs or (node.position is not None and
                        not (0 <= node.position < len(inputs) and inputs[node.position] == node.type_id)):
                    raise ValueError("given does not name a graph input")
                terms = self.type_tokens(node.type_id)
                encoded.extend((-1, 0, len(terms)))
                encoded.extend(terms)
            elif isinstance(node, Apply) and not node.slots and not node.module.manifest.contract.slots:
                origin = self._places.get(id(node.module))
                if origin is None:
                    raise ValueError("graph does not have the plan's exact expert")
                names = self._variables[origin]
                binding = dict(node.binding)
                if len(node.binding) != len(names) or binding.keys() != set(names):
                    raise ValueError("plan binding does not match its native expert contract")
                encoded.extend((origin, len(node.args)))
                for name in names:
                    terms = self.ground_tokens(binding[name])
                    encoded.append(len(terms))
                    encoded.extend(terms)
                encoded.extend(ordinals[id(child)] for child in node.args)
            else:
                raise ValueError("explicit graph tapes require given inputs and applications without slots or maps")
            ordinals[id(node)] = ordinal
        return encoded
