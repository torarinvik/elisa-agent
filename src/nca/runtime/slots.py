"""Ground routes whose experts have slots, run natively (THEORY §20.27).

A ground plan is compiled once into bodies: the route itself, then one body for each
slot filling, each later than the body that names it. The episodes kernel runs a whole
batch in one call. An expert of ABI version 3 calls its slots back into the kernel,
which runs the filling's body and charges every application to the batch's budget.
"""

from __future__ import annotations

from array import array
from collections.abc import Mapping, Sequence

from nca import native
from nca.abi import TypeId
from nca.episodes import Packed, PortExpert, Result, Workspace
from nca.planner import Apply, Given, Plan

_HEADER = 5


class SlotRoute:
    """A ground plan, maps excepted, compiled for the native slotted runtime.

    ``implementations`` maps module references (``id@version``) to their native experts,
    as ``nca.registration.ports`` gives them. An expert whose contract has slots needs ABI
    version 3. Each observation has one nonempty span for each of ``inputs``, in order.
    """

    def __init__(self, plan: Plan, implementations: Mapping[str, PortExpert],
                 inputs: Sequence[TypeId]) -> None:
        kernel = native.load("episodes")
        run = getattr(kernel, "run_slotted_graph", None)
        if run is None:
            raise RuntimeError("slotted routes require an episodes extension with run_slotted_graph")
        self._run = run
        self._calls: dict[str, int] = {}
        self._paths = bytearray()
        self._columns = array("q")
        self._bodies: list[tuple[array[int], int]] = []
        self._implementations = implementations
        self._body(plan, tuple(inputs))
        program = array("q", (len(inputs), 0, 0, 0, len(self._bodies)))
        limit = 0
        for codes, arity in self._bodies:
            limit += len(codes)
            program.extend((limit, arity))
        for codes, _ in self._bodies:
            program.extend(codes)
        self._program = program
        self._paths_bytes = bytes(self._paths)
        self._counters = array("q", (0, 0, 0))

    @property
    def references(self) -> tuple[str, ...]:
        """The module references of the route's calls, indexed as its result's choices are."""
        return tuple(self._calls)

    @property
    def bodies(self) -> int:
        """The route's own body and one for each slot filling."""
        return len(self._bodies)

    def _call(self, node: Apply) -> int:
        manifest = node.module.manifest
        if manifest.ref not in self._calls:
            implementation = self._implementations.get(manifest.ref)
            if implementation is None:
                raise LookupError(f"no native implementation of {manifest.ref}")
            slots = len(manifest.contract.slots)
            if slots and implementation.abi != 3:
                raise ValueError(f"{manifest.ref} has slots, which need an ABI 3 implementation")
            if implementation.abi not in (1, 2, 3) or (implementation.abi == 1 and len(manifest.contract.inputs) != 1):
                raise ValueError(f"{manifest.ref} needs ABI 2 or 3, or ABI 1 with one input")
            if type(implementation.cost) is not int or not 0 < implementation.cost < 2**63:
                raise ValueError("native costs must be positive signed 64-bit integers")
            self._paths.extend(native.library_path(implementation.library))
            self._columns.extend((len(self._paths), len(manifest.contract.inputs), slots,
                                  implementation.cost, implementation.abi))
            self._calls[manifest.ref] = len(self._calls)
        return self._calls[manifest.ref]

    def _body(self, plan: Plan, available: tuple[TypeId, ...]) -> int:
        index = len(self._bodies)
        codes: array[int] = array("q")
        self._bodies.append((codes, len(available)))
        pending: list[Plan | int] = [plan]
        emitted: list[int] = []
        while pending:
            node = pending.pop()
            if isinstance(node, int):
                emitted.append(node)
            elif isinstance(node, Given):
                position = available.index(node.type_id) if node.position is None else node.position
                if not 0 <= position < len(available) or available[position] != node.type_id:
                    raise ValueError(f"no input {node.type_id} at {node.position}")
                emitted.append(-1 - position)
            elif isinstance(node, Apply):
                fillings = [self._body(filling, tuple(inputs))
                            for filling, (inputs, _) in zip(node.slots, node.contract.slots, strict=True)]
                pending.extend(reversed([*fillings]))
                pending.append(self._call(node))
                pending.extend(reversed(node.args))
            else:
                raise ValueError("slotted routes run applications and givens; run maps with GraphSession")
        codes.extend(emitted)
        return index

    def run(self, observations: Packed, *, steps: int, capacity: int, budget: int, confidence: float,
            intermediate_capacity: int | None = None, workspace: Workspace | None = None) -> Result:
        """Run one batch of ``steps`` observations and return its answers and counters."""
        intermediate = capacity if intermediate_capacity is None else intermediate_capacity
        for value in (steps, capacity, budget, intermediate):
            if type(value) is not int or not 0 <= value < 2**63:
                raise ValueError("steps, capacities and budget are signed 64-bit counts")
        if workspace is None:
            workspace = Workspace(steps, capacity)
        workspace._check(steps, capacity)
        program = self._program
        program[1], program[2], program[3] = budget, capacity, intermediate
        self._run(program, self._paths_bytes, self._columns, confidence, observations.data, observations.ends,
                  workspace._storage, workspace._lengths, workspace._choices, self._counters)
        spent, attempts, accepted = self._counters
        return Result(spent, attempts, accepted, workspace._choices, workspace._lengths, capacity,
                      workspace._storage)
