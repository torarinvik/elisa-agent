"""The cheapest plans as Python recursed over them, by which the kernel's prices are tested (``NCA.planMin``,
``NCA.planPareto``)."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, Sequence
from itertools import product

from nca.abi import Binding, Module, TypeId, elem_type, seq_type
from nca.optimize import Option, slot_calls
from nca.planner.terms import Apply, Given, Map, Plan
from reference.assignments_reference import assignments
from reference.index_reference import ProducerIndex
from reference.plan_terms import slot_goals
from reference.planning_reference import _ground_slots_possible, free_bindings, map_candidates


def _instances(index: ProducerIndex, available: Sequence[TypeId], goal: TypeId,
               fuel: int) -> Iterator[tuple[Module, Binding]]:
    """Each module producing ``goal`` with each binding it may be applied at:
    the one the goal selects (THEORY §2.1), extended, for a contract with
    free variables, by every instance pattern search determines (§2.2)."""
    for _, module, binding in index.candidates(goal, index.size):
        if module.manifest.contract.free:
            if not _ground_slots_possible(index, index.size, module, binding, fuel,
                                          index.memo(index.size)):
                continue
            for full in free_bindings(index, available, module, binding, fuel):
                yield module, full
        else:
            yield module, binding


def _given(available: Sequence[TypeId], goal: TypeId, required: frozenset[int]) -> Given | None:
    """The available input of type ``goal`` meeting ``required``, if any."""
    positions = [k for k, t in enumerate(available) if t == goal]
    return next((Given(goal) if k == positions[0] else Given(goal, k)
                 for k in positions if required <= {k}), None)


def plan_min(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
                   length: int, fuel: int, expected: bool = False,
                   required: frozenset[int] = frozenset()) -> tuple[Plan, float] | None:
    index = ProducerIndex(modules)
    memo: dict[tuple[tuple[TypeId, ...], TypeId, int, frozenset[int]],
               tuple[Plan, float] | None] = {}

    def search(avail: tuple[TypeId, ...], t: TypeId, n: int,
               required: frozenset[int] = frozenset()) -> tuple[Plan, float] | None:
        key = (avail, t, n, required)
        if key in memo:
            return memo[key]
        memo[key] = None
        result: tuple[Plan, float] | None = None
        given = _given(avail, t, required) if n > 0 else None
        if given is not None:
            result = (given, 0.0)
        elif n > 0:
            candidates: list[tuple[Plan, float]] = []
            for module, binding in _instances(index, avail, t, n):
                contract = module.manifest.contract.instance(binding)
                fills = [search(inputs, out, n - 1, r) for inputs, out, r in slot_goals(contract)]
                if any(f is None for f in fills):
                    continue
                calls = slot_calls(module.manifest, length, expected)
                slot_cost = sum(c * f[1] for c, f in zip(calls, fills) if f is not None)
                for shares in assignments(required, len(contract.inputs)):
                    subs = [search(avail, i, n - 1, r) for i, r in zip(contract.inputs, shares)]
                    if all(s is not None for s in subs):
                        candidates.append((
                            Apply(module, tuple(s[0] for s in subs if s is not None),
                                  tuple(f[0] for f in fills if f is not None), binding),
                            module.manifest.cost + slot_cost
                            + sum(s[1] for s in subs if s is not None)))
            element_goal = elem_type(t)
            if element_goal is not None:
                for a in map_candidates(index, avail, n):
                    body = search((a,), element_goal, n - 1)
                    source = search(avail, seq_type(a), n - 1, required)
                    if body is not None and source is not None:
                        candidates.append((Map(a, body[0], source[0]),
                                           length * body[1] + source[1]))
            result = min(candidates, key=lambda c: c[1], default=None)
        memo[key] = result
        return result

    return search(tuple(available), goal, fuel, required)


def _frontier(options: list[Option]) -> list[Option]:
    """Non-dominated options, cheapest first."""
    kept: list[Option] = []
    for option in sorted(options, key=lambda o: (o.cost, o.error)):
        if not kept or option.error < kept[-1].error:
            kept.append(option)
    return kept


def plan_pareto(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
                      length: int, errors: Mapping[str, float] | Callable[[Module], float | None],
                      fuel: int = 8, expected: bool = False,
                      required: frozenset[int] = frozenset()) -> list[Option]:
    rate = errors if callable(errors) else (lambda m: errors.get(m.manifest.ref, 0.0))
    index = ProducerIndex(modules)
    memo: dict[tuple[tuple[TypeId, ...], TypeId, int, frozenset[int]], list[Option]] = {}

    def search(avail: tuple[TypeId, ...], t: TypeId, n: int,
               required: frozenset[int] = frozenset()) -> list[Option]:
        key = (avail, t, n, required)
        if key in memo:
            return memo[key]
        memo[key] = []
        if n == 0:
            return []
        given = _given(avail, t, required)
        if given is not None:
            memo[key] = [Option(given, 0.0, 0.0)]
            return memo[key]
        options: list[Option] = []
        for module, binding in _instances(index, avail, t, n):
            own_error = rate(module)
            if own_error is None or not own_error >= 0:
                continue
            manifest = module.manifest
            contract = manifest.contract.instance(binding)
            fills = [search(inputs, out, n - 1, r) for inputs, out, r in slot_goals(contract)]
            calls = slot_calls(manifest, length, expected)
            assess = getattr(module, "assess", None)
            for shares in assignments(required, len(contract.inputs)):
                fronts = [search(avail, i, n - 1, r) for i, r in zip(contract.inputs, shares)]
                for filled in product(*fills):
                    slot_cost, slot_error = (assess(filled) if assess is not None else (
                        sum(c * f.cost for c, f in zip(calls, filled)),
                        sum(c * f.error for c, f in zip(calls, filled))))
                    for combo in product(*fronts):
                        options.append(Option(
                            Apply(module, tuple(o.plan for o in combo),
                                  tuple(f.plan for f in filled), binding),
                            manifest.cost + slot_cost + sum(o.cost for o in combo),
                            own_error + slot_error
                            + sum(o.error for o in combo)))
        element_goal = elem_type(t)
        if element_goal is not None:
            for a in map_candidates(index, avail, n):
                for body, source in product(search((a,), element_goal, n - 1),
                                            search(avail, seq_type(a), n - 1, required)):
                    options.append(Option(Map(a, body.plan, source.plan),
                                          length * body.cost + source.cost,
                                          length * body.error + source.error))
        memo[key] = _frontier(options)
        return memo[key]

    return search(tuple(available), goal, fuel, required)
