"""Symbolic capability planners.

The depth-bounded search mirrors ``NCA.plan`` (``lean/NCA/Planning/Planner.lean``).
``plan`` tries increasing depths, as in ``NCA.planShallow``. ``plan_stable``
uses the earliest successful library prefix, as in ``NCA.planShallowStable``,
which is proved stable: installing modules never changes the route of an
already solvable task. Shallow planning alone lacks that property.

Available types are an ordered sequence, as in the Lean model, because their
order determines the order in which ``map`` candidates are tried.

A module whose contract declares slots (a higher-order expert, ``NCA.HPlan``)
is applied with one plan per slot, planned as a sub-goal whose only available
inputs are the slot's inputs, like a ``map`` body.

A polymorphic contract is applied at the one instance whose output is the goal
(THEORY §2.1, ``NCA.Contract.subst_determined``), found by matching. Variables
the goal leaves free are determined by solving the inputs as pattern goals
with unification (THEORY §2.2, ``NCA.answer_sound``). Elements of the
sequences that polymorphic producers make are ``map`` candidates too.
"""

from __future__ import annotations

import itertools
import os
import warnings
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from functools import lru_cache
from types import ModuleType
from typing import Sequence, Union

from nca import native
from nca.abi import (App, Binding, Contract, Module, ScopedName, Term, TypeId, Var, VarName, elem_type, format_type,
                     parse_type, resolve, seq_type, type_variables, variables_of, unify)
from nca.index import ProducerIndex, rename_apart
from nca.planner.ground import DEFAULT_FRONTIER_BYTES, GroundPlanner, UnsupportedContract, grounded
from nca.planner.scoped_batch import (
    plan_batch as plan_batch,
    ScopedPlans as ScopedPlans,
    ScopedRequests as ScopedRequests,
)
from nca.planner.specialize import (
    DEFAULT_SPECIALIZATION_BYTES,
    CoverageBatch as CoverageBatch,
    FirstMap,
    MapBatch as MapBatch,
    MapPlanner as MapPlanner,
    map_witness,
    PatternSearch,
    specialize as _specialize,
)
from nca.planner.terms import (
    assignments as assignments,
    Given as Given,
    Apply as Apply,
    Map as Map,
    Plan as Plan,
    uses as uses,
    slot_goals as slot_goals,
    output_type as output_type,
)


Memo = dict[tuple[tuple[TypeId, ...], TypeId, int, frozenset[int]], Union[Given, Apply, Map, None]]


def elem_candidates(modules: Sequence[Module], available: Sequence[TypeId]) -> list[TypeId]:
    """Element types of the available sequence types and of the ground sequence
    types modules produce, in that order."""
    outputs = [m.manifest.contract.output for m in modules if not m.manifest.contract.polymorphic]
    return [e for t in (*available, *outputs) if (e := elem_type(t)) is not None]


def _plan(index: ProducerIndex, limit: int, available: Sequence[TypeId], goal: TypeId,
          fuel: int, memo: Memo | None = None, required: frozenset[int] = frozenset(),
          ) -> Plan | None:
    """The planner, memoized on ``(available, goal, fuel, required)`` per library
    prefix, across calls on the same index (Theorem 12.18). The plan uses every
    available input whose position is in ``required``.

    Producers with a non-sequence input outside the forward closure are skipped,
    as in ``NCA.planPruned``, which is proved to return exactly ``NCA.plan``
    given the closure oracle (``NCA.planPruned_eq``, ``NCA.derivable_closure``).

    Planning is a pure function of those arguments for a fixed index and limit,
    so memoization returns exactly what recomputation would; it bounds the work
    by the number of distinct subgoals instead of the number of search paths.
    Nonpositive depth has no solutions.
    """
    memo = index.memo(limit) if memo is None else memo
    key = (tuple(available), goal, fuel, required)
    if key not in memo:
        memo[key] = _search(index, limit, available, goal, fuel, memo, required)
    return memo[key]


def _plan_all(index: ProducerIndex, limit: int,
              goals: Sequence[tuple[Sequence[TypeId], TypeId, frozenset[int]]], fuel: int,
              memo: Memo) -> tuple[Plan, ...] | None:
    """Plans for every ``(available, goal, required)`` sub-goal at depth
    ``fuel - 1``."""
    found = []
    for available, goal, required in goals:
        sub = _plan(index, limit, available, goal, fuel - 1, memo, required)
        if sub is None:
            return None
        found.append(sub)
    return tuple(found)


def _plan_args(index: ProducerIndex, limit: int, available: Sequence[TypeId],
               inputs: Sequence[TypeId], required: frozenset[int], fuel: int,
               memo: Memo) -> tuple[Plan, ...] | None:
    """Plans for ``inputs`` that together use every position in ``required``."""
    # Distinct supplied positions of a repeated type are distinct arguments.
    # Reuse remains possible when fewer positions than occurrences exist.
    positions = frozenset(
        position for kind in set(inputs) if inputs.count(kind) > 1
        for position in [i for i, available_type in enumerate(available)
                         if available_type == kind][:inputs.count(kind)]
    )
    for shares in assignments(required | positions, len(inputs)):
        args = _plan_all(index, limit, [(available, t, r) for t, r in zip(inputs, shares)],
                         fuel, memo)
        if args is not None:
            return args
    return None


def _search(index: ProducerIndex, limit: int, available: Sequence[TypeId], goal: TypeId,
            fuel: int, memo: Memo, required: frozenset[int] = frozenset()) -> Plan | None:
    if fuel <= 0:
        return None
    positions = [k for k, t in enumerate(available) if t == goal]
    for k in positions:
        if required <= {k}:
            return Given(goal) if k == positions[0] else Given(goal, k)
    element_goal = elem_type(goal)
    made = None if element_goal is None else index.seq_elements(available, limit)
    # Theorem 12.20: an element outside the source oracle has no derivable sequence.
    if (element_goal is not None and made is not None and element_goal not in made
            and elem_type(element_goal) is None and not index.covered(element_goal, limit)):
        return None
    reach = index.reachable(available, limit)
    total = index.total(available, limit)
    # NCA.planDepth_eq: an input outside the depth-bounded closure at the
    # remaining fuel has no plan, so its producer is a dead end.
    depth = index.depths(available, limit)
    for position, module, binding in index.candidates(goal, limit):
        if binding:
            if not index.may_produce(available, position, goal, limit):
                continue
            contract = module.manifest.contract.instance(binding)
            needs = frozenset(i for i in contract.inputs
                              if elem_type(i) is None and not variables_of(i))
            if not index.satisfiable(available, needs, limit):
                continue
        else:
            contract = module.manifest.contract
            if not (total or index.needs[position] <= reach):
                continue
            if depth is not None and any(depth.get(i, fuel) > fuel - 2
                                         for i in index.needs[position]):
                continue
        if contract.free:
            found = _apply_free(index, limit, available, module, binding, fuel, memo, required)
            if found is not None:
                return found
            continue
        args = _plan_args(index, limit, available, contract.inputs, required, fuel, memo)
        if args is None:
            continue
        slots = _plan_all(index, limit, slot_goals(contract), fuel, memo)
        if slots is not None:
            return Apply(module, args, slots, binding)
    if element_goal is None:
        return None
    candidates, order = index.element_candidates(available, limit)
    sources = index.sources(element_goal, limit)
    if sources is not None:
        candidates = sorted((a for a in sources if a in order), key=order.__getitem__)

    def map_over(element: TypeId) -> Map | None:
        if made is not None and element not in made and elem_type(element) is None:
            return None
        if not index.may_derive((element,), parse_type(element_goal), limit):
            return None
        body = _plan(index, limit, (element,), element_goal, fuel - 1, memo)
        source = _plan(index, limit, available, seq_type(element), fuel - 1, memo, required)
        return None if body is None or source is None else Map(element, body, source)

    for element in candidates:
        if (mapped := map_over(element)) is not None:
            return mapped
    if index.polymorphic_sequences(limit):
        for element in _polymorphic_sources(index, limit, available, order, fuel - 1, memo):
            if (mapped := map_over(element)) is not None:
                return mapped
    return None


def _polymorphic_sources(index: ProducerIndex, limit: int, available: Sequence[TypeId],
                         known: dict[TypeId, int], fuel: int, memo: Memo) -> Iterator[TypeId]:
    """Further ``map`` candidate elements, beyond ``known``, for sequences that
    polymorphic producers make: the elements the source oracle admits
    (Theorem 12.20), in sorted order, or, when it admits every type, the
    ground elements of the solutions of the pattern goal ``seq[?a]``, in
    search order (THEORY §2.2)."""
    made = index.seq_elements(available, limit)
    if made is not None:
        yield from sorted(made.difference(known))
        return
    seen = set(known)
    for _, solved in _solutions(index, limit, available, _SOURCE, {}, fuel, memo):
        element = resolve(_SOURCE.args[0], solved)
        if not type_variables(element) and (type_id := format_type(element)) not in seen:
            seen.add(type_id)
            yield type_id


_SOURCE = App("seq", (Var("element"),))
"""The pattern of ``map`` sources. Elements of sequences that only
polymorphic producers make are found by solving it (THEORY §2.2)."""


@dataclass(frozen=True)
class _Open:
    """An application found for a pattern goal, before the answer substitution
    is known: the module, its argument plans, and its variables' names in the
    search (renamed apart)."""

    module: Module
    args: tuple["_Partial", ...]
    renaming: tuple[tuple[str, ScopedName], ...]
    available: tuple[TypeId, ...]
    fuel: int


@dataclass(frozen=True)
class _OpenMap:
    element: TypeId
    body: "_Partial"
    source: Plan


_Partial = Union[Plan, _Open, _OpenMap]
def _solutions(index: ProducerIndex, limit: int, available: Sequence[TypeId], pattern: Term,
               binding: dict[VarName, Term], fuel: int, memo: Memo,
               ) -> Iterator[tuple[_Partial, dict[VarName, Term]]]:
    """Plans producing instances of ``pattern`` under ``binding``, with the
    binding each extends, in search order (THEORY §2.2)."""
    if fuel <= 0:
        return
    goal = resolve(pattern, binding)
    if not type_variables(goal):
        found = _plan(index, limit, available, format_type(goal), fuel, memo)
        if found is not None:
            yield found, binding
        return
    for type_id in available:
        extended = dict(binding)
        if unify(goal, parse_type(type_id), extended):
            yield Given(type_id), extended
    for position in index.pattern_candidates(available, goal, limit):
        module = index.modules[position]
        # At depth one, a contract with inputs cannot solve even its first input.
        if fuel == 1 and module.manifest.contract.inputs:
            continue
        if (module.manifest.contract.slots and
                not _ground_slots_possible(index, limit, module, (), fuel, memo)):
            continue
        renaming, inputs, output = rename_apart(module.manifest.contract, ())
        extended = dict(binding)
        if not unify(goal, output, extended):
            continue
        if (not isinstance(goal, Var) and module.manifest.contract.slots and
                not _resolved_slots_possible(index, limit, module, renaming, extended, fuel, memo)):
            continue
        names = tuple(renaming.items())
        for args, solved in _solve_inputs(index, limit, available, inputs, extended,
                                          fuel, memo):
            yield _Open(module, args, names, tuple(available), fuel), solved
    # A map requires a source and body at a strictly smaller positive depth.
    if fuel > 1 and isinstance(goal, App) and goal.name == "seq" and len(goal.args) == 1:
        elements, order = index.element_candidates(available, limit)
        candidates: Iterable[TypeId] = elements
        body_goal = resolve(goal.args[0], binding)
        if not type_variables(body_goal):
            sources = index.sources(format_type(body_goal), limit)
            if sources is not None:
                candidates = sorted((a for a in sources if a in order), key=order.__getitem__)
        made = index.seq_elements(available, limit)
        if index.polymorphic_sequences(limit):
            candidates = itertools.chain(
                candidates, _polymorphic_sources(index, limit, available, order, fuel - 1, memo))
        for element in candidates:
            if made is not None and element not in made and elem_type(element) is None:
                continue
            if not index.may_derive((element,), body_goal, limit):
                continue
            source = _plan(index, limit, available, seq_type(element), fuel - 1, memo)
            if source is None:
                continue
            for body, solved in _solutions(index, limit, (element,), goal.args[0], binding,
                                           fuel - 1, memo):
                yield _OpenMap(element, body, source), solved


def _solve_inputs(index: ProducerIndex, limit: int, available: Sequence[TypeId],
                  inputs: Sequence[Term], binding: dict[VarName, Term], fuel: int, memo: Memo,
                  ) -> Iterator[tuple[tuple[_Partial, ...], dict[VarName, Term]]]:
    """Solutions for every input in turn, backtracking over earlier inputs'
    alternatives."""
    if not inputs:
        yield (), binding
        return
    if len(inputs) == 1:
        for first, extended in _solutions(index, limit, available, inputs[0], binding,
                                          fuel - 1, memo):
            yield (first,), extended
        return
    # Later inputs that are already ground cannot be repaired by solving this one.
    if binding and fuel > 0:
        for pattern in inputs[1:]:
            ground = resolve(pattern, binding)
            if (not type_variables(ground) and
                    _plan(index, limit, available, format_type(ground), fuel - 1, memo) is None):
                return
    for first, extended in _solutions(index, limit, available, inputs[0], binding,
                                      fuel - 1, memo):
        for rest, solved in _solve_inputs(index, limit, available, inputs[1:], extended, fuel,
                                          memo):
            yield (first, *rest), solved


def _close(index: ProducerIndex, limit: int, node: _Partial, binding: dict[VarName, Term],
           memo: Memo) -> Plan | None:
    """``node`` with the answer substitution applied, its slots planned; ``None``
    if a variable is undetermined (the candidate is ambiguous) or a slot has no
    plan."""
    if isinstance(node, _OpenMap):
        body = _close(index, limit, node.body, binding, memo)
        return None if body is None else Map(node.element, body, node.source)
    if not isinstance(node, _Open):
        return node
    values = {v: resolve(Var(r), binding) for v, r in node.renaming}
    if any(type_variables(t) for t in values.values()):
        return None
    applied = tuple(sorted((v, format_type(t)) for v, t in values.items()))
    original = node.module.manifest.contract
    contract = original.instance(applied)
    # An output-determined producer has the same ordinary argument
    # obligations whether queried directly or closed inside a pattern.
    if not original.free and any(contract.inputs.count(t) > 1 for t in node.available):
        arguments = _plan_args(index, limit, node.available, contract.inputs,
                               frozenset(), node.fuel, memo)
        if arguments is None:
            return None
    else:
        args = [_close(index, limit, a, binding, memo) for a in node.args]
        if any(a is None for a in args):
            return None
        arguments = tuple(a for a in args if a is not None)
    slots = _plan_all(index, limit, slot_goals(contract), node.fuel, memo)
    if slots is None:
        return None
    return Apply(node.module, arguments, slots, applied)


def _free_instances(index: ProducerIndex, limit: int, available: Sequence[TypeId],
                    module: Module, binding: Binding, fuel: int, memo: Memo,
                    distinct: bool = False,
                    ) -> Iterator[tuple[tuple[Plan, ...], Binding]]:
    """Argument plans and full bindings of ``module``, in search order, for a
    ground goal that matched it with ``binding``: its free variables
    determined by pattern search over its inputs at depth ``fuel - 1``.
    With ``distinct``, close only until each binding has one valid plan."""
    renaming, inputs, _ = rename_apart(module.manifest.contract, binding)
    # A ground input cannot be changed by solving earlier pattern inputs.
    if fuel > 0 and any(not type_variables(t) and
                        _plan(index, limit, available, format_type(t), fuel - 1, memo) is None
                        for t in inputs):
        return
    found: set[Binding] = set()
    for args, solved in _solve_inputs(index, limit, available, inputs, {}, fuel, memo):
        free = {v: resolve(Var(r), solved) for v, r in renaming.items()}
        if any(type_variables(t) for t in free.values()):
            continue
        full = tuple(sorted((*binding, *((v, format_type(t)) for v, t in free.items()))))
        if distinct and full in found:
            continue
        closed = [_close(index, limit, a, solved, memo) for a in args]
        if all(a is not None for a in closed):
            if distinct:
                found.add(full)
            yield tuple(a for a in closed if a is not None), full


def _apply_free(index: ProducerIndex, limit: int, available: Sequence[TypeId], module: Module,
                binding: Binding, fuel: int, memo: Memo,
                required: frozenset[int] = frozenset()) -> Apply | None:
    """``module`` applied for a ground goal that matched it with ``binding``,
    its free variables determined by pattern search over its inputs. Under a
    requirement, each instance found is applied like a ground contract."""
    if not _ground_slots_possible(index, limit, module, binding, fuel, memo):
        return None
    for args, full in _free_instances(index, limit, available, module, binding, fuel, memo,
                                      distinct=True):
        contract = module.manifest.contract.instance(full)
        if required:
            found = _plan_args(index, limit, available, contract.inputs, required, fuel, memo)
            if found is None:
                continue
            args = found
        slots = _plan_all(index, limit, slot_goals(contract), fuel, memo)
        if slots is not None:
            return Apply(module, args, slots, full)
    return None


def _ground_slots_possible(index: ProducerIndex, limit: int, module: Module,
                           binding: Binding, fuel: int, memo: Memo) -> bool:
    """Reject a fully determined slot with no filling before expanding inputs."""
    contract = module.manifest.contract
    if not contract.slots:
        return True
    for inputs, output, required in _ground_slot_goals(contract.instance(binding)):
        if _plan(index, limit, inputs, output, fuel - 1, memo, required) is None:
            return False
    return True


@lru_cache(maxsize=65536)
def _ground_slot_goals(contract: Contract) -> tuple[tuple[tuple[TypeId, ...], TypeId, frozenset[int]], ...]:
    return tuple((inputs, output, required) for inputs, output, required in slot_goals(contract)
                 if not any(variables_of(t) for t in (*inputs, output)))


@lru_cache(maxsize=65536)
def _slot_variables(contract: Contract) -> frozenset[str]:
    return frozenset(v for inputs, output in contract.slots for t in (*inputs, output)
                     for v in variables_of(t) if isinstance(v, str))


def _resolved_slots_possible(index: ProducerIndex, limit: int, module: Module,
                             renaming: dict[str, ScopedName], binding: dict[VarName, Term],
                             fuel: int, memo: Memo) -> bool:
    """Check slots made ground by unifying a candidate's output."""
    ground = []
    for name in _slot_variables(module.manifest.contract):
        value = binding.get(renaming[name])
        if value is None:
            continue
        value = resolve(value, binding)
        if not type_variables(value):
            ground.append((name, format_type(value)))
    return not ground or _ground_slots_possible(index, limit, module, tuple(sorted(ground)),
                                                fuel, memo)


def free_bindings(index: ProducerIndex, available: Sequence[TypeId], module: Module,
                  binding: Binding, fuel: int) -> list[Binding]:
    """The full bindings, each once in search order, of the instances of
    ``module`` producing a ground goal it matched with ``binding`` whose
    inputs pattern search plans from ``available`` at depth ``fuel - 1``
    (THEORY §2.2). These are the instances the planner can apply."""
    return [full for _, full in _free_instances(
        index, index.size, available, module, binding, fuel, index.memo(index.size), distinct=True)]


def map_candidates(index: ProducerIndex, available: Sequence[TypeId], fuel: int) -> list[TypeId]:
    """Every ``map`` candidate element the planner tries for a sequence goal
    at depth ``fuel``, each once in its order (THEORY §2): the enumerated
    elements, then those of sequences polymorphic producers make."""
    found, order = index.element_candidates(available, index.size)
    if index.polymorphic_sequences(index.size):
        found = [*found, *_polymorphic_sources(index, index.size, available, order, fuel - 1,
                                               index.memo(index.size))]
    return list(dict.fromkeys(found))


def _shallow(index: ProducerIndex, limit: int, available: Sequence[TypeId], goal: TypeId,
             fuel: int, required: frozenset[int] = frozenset()) -> Plan | None:
    """Try depth limits in order, retaining installation order within a limit."""
    for depth in range(1, fuel + 1):
        route = _plan(index, limit, available, goal, depth, required=required)
        if route is not None:
            return route
    return None


def _request_kernel(available: Sequence[TypeId], goal: TypeId) -> ModuleType:
    kernel = native.load("planning")
    if kernel is None:
        raise UnsupportedContract("missing planning extension")
    if any(variables_of(t) for t in (*available, goal)):
        raise UnsupportedContract("open request types")
    return kernel


def _native_shallow(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
                    fuel: int, required: frozenset[int]) -> Plan | None:
    kernel = _request_kernel(available, goal)
    try:
        prepared = None
        if (not required and any(m.manifest.contract.variables for m in modules)
                and grounded(modules, available, (goal,))):
            prepared = _specialize(kernel, modules, available, (goal,), fuel, DEFAULT_SPECIALIZATION_BYTES)
            if isinstance(prepared, FirstMap):
                try:
                    route = map_witness(kernel, modules, available, goal, prepared,
                                        DEFAULT_FRONTIER_BYTES // 8)
                except kernel.PlanningError as error:
                    if error.code != 5:  # Repeated arguments need position expansion.
                        raise
                else:
                    if route is None and prepared.depth < fuel:
                        raise UnsupportedContract(f"map source needs additional scopes beyond depth {prepared.depth}")
                    return route
        planner = GroundPlanner(modules, available, goals=(goal,), required=required,
                                specialization_fuel=fuel, _probe=True, _prepared=prepared)
        depth = planner._depth_limit if planner._depth_limit is not None else fuel
        route = planner.shallow(goal, fuel=depth)
        complete = depth - int(planner._priority_probe)
        if route is None and complete < fuel:
            raise UnsupportedContract(f"map source needs additional scopes beyond depth {complete}")
        return route
    except UnsupportedContract as grounding_error:
        if required:
            raise
        if any(m.manifest.contract.free for m in modules):
            try:
                search = PatternSearch(kernel, modules, available, goal)
                search.run(fuel)
                return search.result(0)
            except UnsupportedContract as error:
                raise UnsupportedContract(f"{grounding_error}. Pattern search unavailable ({error})") from error
        try:
            batch = MapBatch(modules, [(available, goal, fuel)])
        except ValueError as error:
            raise UnsupportedContract(f"{grounding_error}. Map search unavailable ({error})") from error
        try:
            batch.run()
            return batch.result(0)
        except UnsupportedContract as error:
            raise UnsupportedContract(f"{grounding_error}. Map search failed ({error})") from error


def plan(
    modules: Sequence[Module],
    available: Sequence[TypeId],
    goal: TypeId,
    fuel: int = 8,
    required: frozenset[int] = frozenset(),
) -> Plan | None:
    """Backward-chain from ``goal`` to ``available`` types within ``fuel`` depth,
    using every available input whose position is in ``required``.

    Prefer the lowest depth at which a plan is found; within that depth,
    modules are tried in installation order. A sequence goal with no producing
    module is planned by mapping an elementwise plan over a source sequence.
    """
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return None
    if os.getenv("NCA_NATIVE") != "0":
        try:
            return _native_shallow(modules, available, goal, fuel, required)
        except (UnsupportedContract, MemoryError) as error:
            warnings.warn(f"plan is using Python search ({error}). "
                          "Use GroundPlanner.shallow for native-only search.",
                          RuntimeWarning, stacklevel=2)
    return _shallow(ProducerIndex(modules), len(modules), available, goal, fuel, required)


def plan_task(
    modules: Sequence[Module],
    inputs: Sequence[TypeId],
    goal: TypeId,
    fuel: int = 8,
) -> Plan | None:
    """Plan a task using every supplied input position.

    Unlike type reachability, a task contract gives each input a role; a
    route that ignores any supplied position does not fulfill that contract.
    """
    return plan(modules, inputs, goal, fuel, required=frozenset(range(len(inputs))))


def plan_stable(
    modules: Sequence[Module],
    available: Sequence[TypeId],
    goal: TypeId,
    fuel: int = 8,
) -> Plan | None:
    """Plan with the shortest prefix of installed modules that succeeds."""
    return plan_stable_indexed(ProducerIndex(modules), available, goal, fuel)


def _witness_prefix(index: ProducerIndex, witness: Plan) -> int:
    """An upper bound on the first prefix that admits this witness."""
    positions = {id(index.modules[i]): i + 1 for i in range(index.size - 1, -1, -1)}
    limit = 0
    pending = [witness]
    while pending:
        node = pending.pop()
        if isinstance(node, Apply):
            limit = max(limit, positions[id(node.module)])
            pending.extend((*node.args, *node.slots))
        elif isinstance(node, Map):
            # A map can produce an intermediate sequence whose type only
            # enters the source catalog through a later, unused declaration.
            if isinstance(node.source, Map):
                return index.size
            pending.extend((node.source, node.body))
    return limit


def plan_stable_indexed(
    index: ProducerIndex,
    available: Sequence[TypeId],
    goal: TypeId,
    fuel: int = 8,
    required: frozenset[int] = frozenset(),
) -> Plan | None:
    """Find the least feasible prefix, then its shallowest witness.

    In the reference search a shallow witness bounds the upper prefix before testing
    earlier prefixes at full depth. An earlier prefix can still win with a
    deeper plan because success is monotone in the prefix (``NCA.plan_prefix_mono``).
    A route found earlier on the same index is returned as it is: installing
    modules never changes a route (``NCA.planShallowStable_append``).
    """
    key = (tuple(available), goal, fuel, required)
    found = index.routes.get(key)
    if found is not None and (found[1] is not None or found[0] == index.size):
        return found[1]
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return None
    if os.getenv("NCA_NATIVE") != "0":
        try:
            _request_kernel(available, goal)
            planner = GroundPlanner(index.modules, available, goals=(goal,), required=required,
                                    specialization_fuel=fuel)
            selected = planner.stable(goal, fuel=fuel)
        except (UnsupportedContract, MemoryError) as error:
            warnings.warn(f"plan_stable is using Python search ({error}). "
                          "Use GroundPlanner.stable for native-only search.",
                          RuntimeWarning, stacklevel=2)
        else:
            if selected is None:
                index.routes[key] = (index.size, None)
                return None
            prefix, depth, answer = selected
            index.memo(prefix)[tuple(available), goal, depth, required] = answer
            index.routes[key] = (prefix, answer)
            return answer
    route = None
    witness = _shallow(index, index.size, available, goal, fuel, required)
    if witness is not None:
        low, high = 0, _witness_prefix(index, witness)
        while low < high:
            middle = (low + high) // 2
            if _plan(index, middle, available, goal, fuel, required=required) is None:
                low = middle + 1
            else:
                high = middle
        route = _shallow(index, low, available, goal, fuel, required)
        index.routes[key] = (low, route)
    else:
        index.routes[key] = (index.size, None)
    return route
