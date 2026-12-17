"""Ground routes whose experts have slots, run natively (THEORY §20.27).

A ground plan is compiled once into bodies: the route itself, then one body for each
slot filling, each later than the body that names it. The episodes kernel runs a whole
batch in one call. An expert of ABI version 3 calls its slots back into the kernel,
which runs the filling's body and charges every application to the batch's budget.

`SlotRoute` compiles one decoded plan in Python. `SlotPrograms` has Elisa compile every
plan of a planned batch at once, so planning feeds execution without decoding a plan.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Mapping, Sequence
from typing import NamedTuple, overload

from nca import native
from nca.abi import Manifest, Module, Slot, TypeId
from nca.episodes import Packed, PortExpert, Result, Workspace
from nca.planner import Apply, Given, Plan
from nca.planner.scoped_batch import _FAILURES, _RESOURCE_LIMIT, _UNSUPPORTED, ScopedPlans

_HEADER = 5


def _runner(name: str = "run_slotted_graph") -> Callable[..., None]:
    run = getattr(native.load("episodes"), name, None)
    if run is None:
        raise RuntimeError(f"slotted routes require an episodes extension with {name}")
    return run


def _counts(*values: int) -> None:
    for value in values:
        if type(value) is not int or not 0 <= value < 2**63:
            raise ValueError("steps, capacities and budget are signed 64-bit counts")


def _column(manifest: Manifest, implementation: PortExpert) -> tuple[bytes, int, int, int, int]:
    """The library path, ports, slots, cost and ABI the runner calls `implementation` with."""
    slots = len(manifest.contract.slots)
    if slots and implementation.abi != 3:
        raise ValueError(f"{manifest.ref} has slots, which need an ABI 3 implementation")
    if implementation.abi not in (1, 2, 3) or (implementation.abi == 1 and len(manifest.contract.inputs) != 1):
        raise ValueError(f"{manifest.ref} needs ABI 2 or 3, or ABI 1 with one input")
    if type(implementation.cost) is not int or not 0 < implementation.cost < 2**63:
        raise ValueError("native costs must be positive signed 64-bit integers")
    return (native.library_path(implementation.library), len(manifest.contract.inputs), slots,
            implementation.cost, implementation.abi)


def _run(run: Callable[..., None], program: array[int], paths: bytes, columns: array[int],
         observations: Packed, steps: int, capacity: int, budget: int, confidence: float,
         intermediate_capacity: int | None, workspace: Workspace | None) -> Result:
    """Runs one batch of `program` and gives its answers and counters."""
    intermediate = capacity if intermediate_capacity is None else intermediate_capacity
    _counts(steps, capacity, budget, intermediate)
    if workspace is None:
        workspace = Workspace(steps, capacity)
    workspace._check(steps, capacity)
    program[1], program[2], program[3] = budget, capacity, intermediate
    if workspace._counters is None:
        workspace._counters = array("q", (0, 0, 0))
    counters = workspace._counters
    run(program, paths, columns, confidence, observations.data, observations.ends,
        workspace._storage, workspace._lengths, workspace._choices, counters)
    spent, attempts, accepted = counters
    return Result(spent, attempts, accepted, workspace._choices, workspace._lengths, capacity,
                  workspace._storage)


class _Fillings(NamedTuple):
    application: Apply
    slots: tuple[Slot, ...]
    bodies: list[int]
    available: tuple[TypeId, ...]
    codes: array[int]


class SlotRoute:
    """A ground plan, maps excepted, compiled for the native slotted runtime.

    ``implementations`` maps module references (``id@version``) to their native experts,
    as ``nca.registration.ports`` gives them. An expert whose contract has slots needs ABI
    version 3. Each observation has one nonempty span for each of ``inputs``, in order.
    """

    def __init__(self, plan: Plan, implementations: Mapping[str, PortExpert],
                 inputs: Sequence[TypeId]) -> None:
        self._run = _runner()
        self._calls: dict[str, int] = {}
        self._paths = bytearray()
        self._columns = array("q")
        self._implementations = implementations
        bodies = self._compile(plan, tuple(inputs))
        program = array("q", (len(inputs), 0, 0, 0, len(bodies)))
        limit = 0
        for codes, arity in bodies:
            limit += len(codes)
            program.extend((limit, arity))
        for codes, _ in bodies:
            program.extend(codes)
        self._program = program
        self._paths_bytes = bytes(self._paths)

    @property
    def references(self) -> tuple[str, ...]:
        """The module references of the route's calls, indexed as its result's choices are."""
        return tuple(self._calls)

    @property
    def bodies(self) -> int:
        """The route's own body and one for each slot filling."""
        return self._program[4]

    def _call(self, node: Apply) -> int:
        manifest = node.module.manifest
        reference = manifest.ref
        if reference not in self._calls:
            implementation = self._implementations.get(reference)
            if implementation is None:
                raise LookupError(f"no native implementation of {reference}")
            path, *column = _column(manifest, implementation)
            self._paths.extend(path)
            self._columns.extend((len(self._paths), *column))
            self._calls[reference] = len(self._calls)
        return self._calls[reference]

    def _compile(self, plan: Plan, inputs: tuple[TypeId, ...]) -> list[tuple[array[int], int]]:
        """Open fillings depth first, preserving call indices and each body's own inputs."""
        codes: array[int] = array("q")
        available = inputs
        bodies = [(codes, len(inputs))]
        pending: list[Plan | int | _Fillings] = [plan]
        while pending:
            node = pending.pop()
            if isinstance(node, int):
                codes.append(node)
            elif isinstance(node, Given):
                position = available.index(node.type_id) if node.position is None else node.position
                if not 0 <= position < len(available) or available[position] != node.type_id:
                    raise ValueError(f"no input {node.type_id} at {node.position}")
                codes.append(-1 - position)
            else:
                if isinstance(node, Apply):
                    application = node
                    slots = node.contract.slots
                    if len(node.slots) != len(slots):
                        raise ValueError("slot count does not match the applied contract")
                    if not slots:
                        pending.append(self._call(node))
                        pending.extend(reversed(node.args))
                        continue
                    indices: list[int] = []
                    node = _Fillings(application, slots, indices, available, codes)
                elif isinstance(node, _Fillings):
                    application, slots, indices, available, codes = node
                else:
                    raise ValueError("slotted routes run applications and givens; run maps with GraphSession")
                slot = len(indices)
                if slot < len(slots):
                    pending.append(node)
                    pending.append(application.slots[slot])
                    indices.append(len(bodies))
                    available = slots[slot][0]
                    codes = array("q")
                    bodies.append((codes, len(available)))
                else:
                    pending.extend(reversed(indices))
                    pending.append(self._call(application))
                    pending.extend(reversed(application.args))
        return bodies

    def run(self, observations: Packed, *, steps: int, capacity: int, budget: int, confidence: float,
            intermediate_capacity: int | None = None, workspace: Workspace | None = None) -> Result:
        """Run one batch of ``steps`` observations and return its answers and counters."""
        return _run(self._run, self._program, self._paths_bytes, self._columns, observations, steps,
                    capacity, budget, confidence, intermediate_capacity, workspace)


class SlotCalls:
    """The runner's calls for a library: each implemented module's expert, built once.

    ``implementations`` maps module references to native experts, as for `SlotRoute`.
    Every implemented module has one call, indexed as ``references`` is; a result names
    its choices by those indices. `calls[rule]` is module `rule`'s call, or -1."""

    def __init__(self, modules: Sequence[Module], implementations: Mapping[str, PortExpert]) -> None:
        paths, columns, calls = bytearray(), array("q"), array("q")
        references: dict[str, int] = {}
        for module in modules:
            manifest = module.manifest
            implementation = implementations.get(manifest.ref)
            if implementation is not None and manifest.ref not in references:
                path, *column = _column(manifest, implementation)
                paths.extend(path)
                columns.extend((len(paths), *column))
                references[manifest.ref] = len(references)
            calls.append(references.get(manifest.ref, -1))
        self.modules = tuple(modules)
        self.paths, self.columns, self.calls = bytes(paths), columns, calls
        self.references: tuple[str, ...] = tuple(references)


class SlotObservations:
    """One batch of observations for each request of a planned batch, packed once: request
    i's are ``observations[i]``, as `SlotRoute.run` takes them."""

    def __init__(self, observations: Sequence[Packed]) -> None:
        payload, self.payload_ends = bytearray(), array("q")
        self.ends, self.observation_ends = array("q"), array("q")
        for packed in observations:
            payload += packed.data
            self.payload_ends.append(len(payload))
            self.ends.extend(packed.ends)
            self.observation_ends.append(len(self.ends))
        self.payload = bytes(payload)

    def __len__(self) -> int:
        return len(self.payload_ends)


class SlotWorkspace:
    """Reusable output buffers for a fixed batch shape. Reuse invalidates the previous
    SlotBatch. Individual Result objects already read from it remain independent.
    Only the bytes selected by Result.value are defined.
    """

    def __init__(self, requests: int, steps: int, capacity: int) -> None:
        _counts(requests, steps, capacity)
        self._shape = requests, steps, capacity
        self._outputs = Workspace(steps * requests, capacity)
        self._rows = array("q", range(steps, steps * requests + 1, steps)) if steps else array("q", [0]) * requests
        self._counters = array("q", [0]) * (3 * requests)


class SlotPrograms:
    """The plans of a planned batch, compiled in Elisa for the native slotted runtime.

    ``calls`` gives the experts that run the plans' modules: `SlotCalls` built once for the
    plans' library, or a mapping from module references to native experts. A request whose
    plan uses a map or a module without an implementation cannot run here.
    """

    def __init__(self, plans: ScopedPlans, calls: SlotCalls | Mapping[str, PortExpert]) -> None:
        self._run, self._run_all = _runner(), _runner("run_slotted_programs")
        if not isinstance(calls, SlotCalls):
            calls = SlotCalls(plans.modules, calls)
        elif len(calls.modules) != len(plans.modules) or any(a is not b for a, b in zip(calls.modules, plans.modules)):
            raise ValueError("the calls were built for another library")
        self._paths, self._columns, self.references = calls.paths, calls.columns, calls.references
        self._words, self._ends, self.statuses = plans.slotted(calls.calls)

    def __len__(self) -> int:
        return len(self.statuses)

    def _span(self, index: int) -> tuple[int, int]:
        """Where request `index`'s program lies among the words, empty when it has no plan.

        Raises `LookupError` when the plan cannot run here, `MemoryError` when its search
        ran out of its budgets and `ValueError` for any other failure."""
        status = self.statuses[index]
        if status == _UNSUPPORTED:
            raise LookupError(f"request {index}'s plan has a map or a module without a native implementation")
        if status == _RESOURCE_LIMIT:
            raise MemoryError(f"request {index} exceeds its grounding, expansion or decision budget")
        if status:
            raise ValueError(f"request {index}: {_FAILURES[status - 1]}")
        return self._ends[index - 1] if index else 0, self._ends[index]

    def program(self, index: int) -> array[int] | None:
        """Request `index`'s program, or None when it has no plan; failures raise as `run_all`'s do."""
        start, stop = self._span(range(len(self))[index] if index < 0 else index)
        return self._words[start:stop] if stop > start else None

    def run(self, index: int, observations: Packed, *, steps: int, capacity: int, budget: int,
            confidence: float, intermediate_capacity: int | None = None,
            workspace: Workspace | None = None) -> Result | None:
        """Run one batch of ``steps`` observations through request `index`'s program, as
        `SlotRoute.run` does, or give None when the request has no plan."""
        program = self.program(index)
        if program is None:
            return None
        return _run(self._run, program, self._paths, self._columns, observations, steps, capacity,
                    budget, confidence, intermediate_capacity, workspace)

    def run_all(self, observations: SlotObservations | Sequence[Packed], *, steps: int, capacity: int,
                budget: int, confidence: float, intermediate_capacity: int | None = None,
                workspace: SlotWorkspace | None = None) -> SlotBatch:
        """Run every request's program in one Elisa call, request i on its ``steps``
        observations, each from its own ``budget``; the experts load once for the batch.
        Observations used again are best packed once as `SlotObservations`. A request
        without a plan runs nothing. Raises as `program` does for a request whose plan
        failed, before anything runs. Supply a matching `SlotWorkspace` to reuse output
        buffers across batches, even when the plans change."""
        if not isinstance(observations, SlotObservations):
            observations = SlotObservations(observations)
        if len(observations) != len(self):
            raise ValueError("give one batch of observations to each request")
        intermediate = capacity if intermediate_capacity is None else intermediate_capacity
        _counts(steps, capacity, budget, intermediate)
        if self.statuses.count(0) != len(self.statuses):
            for index in range(len(self)):
                self._span(index)
        count = len(self)
        if workspace is None:
            workspace = SlotWorkspace(count, steps, capacity)
        elif workspace._shape != (count, steps, capacity):
            raise ValueError("slot workspace must match the request count, steps and capacity")
        outputs, counters = workspace._outputs, workspace._counters
        self._run_all(self._words, self._ends, self._paths, self._columns, array("q", (budget, capacity, intermediate)),
                      confidence, observations.payload, observations.payload_ends, observations.ends,
                      observations.observation_ends, workspace._rows, outputs._storage, outputs._lengths,
                      outputs._choices, counters)
        return SlotBatch(self._ends, steps, capacity, outputs, counters)


class SlotBatch(Sequence[Result | None]):
    """The results of one `SlotPrograms.run_all` call, each built when it is read: request
    i's result, or None when it had no plan."""

    def __init__(self, program_ends: array[int], steps: int, capacity: int, workspace: Workspace,
                 counters: array[int]) -> None:
        self._program_ends, self._steps, self._capacity = program_ends, steps, capacity
        self._workspace, self._counters = workspace, counters

    def __len__(self) -> int:
        return len(self._program_ends)

    @overload
    def __getitem__(self, index: int) -> Result | None: ...

    @overload
    def __getitem__(self, index: slice) -> Sequence[Result | None]: ...

    def __getitem__(self, index: int | slice) -> Result | None | Sequence[Result | None]:
        if isinstance(index, slice):
            return [self[item] for item in range(*index.indices(len(self)))]
        if index < 0:
            index = range(len(self))[index]
        ends = self._program_ends
        if ends[index] == (ends[index - 1] if index else 0):
            return None
        first, stop = index * self._steps, (index + 1) * self._steps
        workspace, counters = self._workspace, self._counters
        return Result(counters[3 * index], counters[3 * index + 1], counters[3 * index + 2],
                      workspace._choices[first:stop], workspace._lengths[first:stop], self._capacity,
                      workspace._storage[first * self._capacity:stop * self._capacity])
