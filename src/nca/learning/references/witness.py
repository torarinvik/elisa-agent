"""The Python reference of the native search by witnesses' suggestions (``nca.learning.witness.propose``)."""

from collections.abc import Callable, Iterable, Sequence
from itertools import chain, product
from typing import Any

from nca.abi import Contract, Message, Module, TypeId
from nca.learning.references.questions import value_key
from nca.learning.witness import QuerySession, Request, SearchStats, Specification, decompositions
from nca.planner import Apply, Given, Plan, uses
from nca.router import infer
from nca.runtime import BudgetExceeded, UnresolvedRequest, execute
from nca.workspace import Workspace


def propose(modules: Sequence[Module], target: Specification, *, universe: tuple[TypeId, ...],
            depth: int, expansions: int, execution_budget: int,
            fallback: Callable[[Specification, int], Plan | None],
            hints: Callable[[Module, Contract, Specification], Iterable[tuple[tuple[Any, ...], ...]]] | None,
            stats: SearchStats, queries: QuerySession | None, charge: Callable[[], bool] | None,
            agree: Callable[[Any, Any], bool]) -> Plan | None:
    """The search on checked arguments."""
    memo: dict[tuple[Any, ...], Plan] = {}
    active: set[tuple[Any, ...]] = set()
    remaining = expansions

    def spend() -> bool:
        nonlocal remaining
        if remaining <= 0:
            return False
        if charge is not None and not charge():
            return False
        remaining -= 1
        stats.expansions += 1
        return True

    def valid(goal: Specification, route: Plan) -> bool:
        if (infer(modules, goal.contract.inputs, route) != goal.contract.output
                or not goal.required <= uses(route, goal.contract.inputs)):
            return False
        for index, example in enumerate(goal.examples):
            messages = tuple(Message(typ, value, "witness-input", message_id=f"{index}:{position}")
                             for position, (typ, value) in enumerate(zip(
                                 goal.contract.inputs, example.inputs, strict=True)))
            workspace = Workspace()
            try:
                if charge is not None and not charge():
                    return False
                stats.evaluations += 1
                result = execute(route, messages, workspace, execution_budget).payload
                if not agree(result, example.output):
                    return False
            except (BudgetExceeded, UnresolvedRequest, ValueError, TypeError, IndexError, KeyError):
                return False
        return True

    def solve(goal: Specification, fuel: int) -> Plan | None:
        previous = stats.path
        try:
            return solve_scoped(goal, fuel)
        finally:
            stats.path = previous

    def solve_scoped(goal: Specification, fuel: int) -> Plan | None:
        if fuel <= 0 or not spend():
            return None
        try:
            key = (goal.contract, goal.required, fuel, tuple((value_key(example.inputs), value_key(example.output))
                                             for example in goal.examples))
        except (TypeError, RecursionError):
            key = None
        if key is not None and key in memo:
            return memo[key]
        active_key = None if key is None else (key[0], key[1], key[3])
        if active_key is not None and active_key in active:
            return None
        if active_key is not None:
            active.add(active_key)
        try:
            return search(goal, fuel, key)
        finally:
            if active_key is not None:
                active.remove(active_key)

    def search(goal: Specification, fuel: int, key: tuple[Any, ...] | None) -> Plan | None:
        for position, typ in enumerate(goal.contract.inputs):
            if typ == goal.contract.output:
                route = Given(typ, position)
                if valid(goal, route):
                    if key is not None:
                        memo[key] = route
                    return route
        for module in modules:
            pattern = module.manifest.contract
            if pattern.inputs or pattern.slots:
                continue
            binding = pattern.producing(goal.contract.output)
            if binding is None or frozenset(name for name, _ in binding) != pattern.variables:
                continue
            if not spend():
                return None
            route = Apply(module, (), binding=binding)
            if valid(goal, route):
                if key is not None:
                    memo[key] = route
                return route
        # A single pure application to available inputs is a complete shallow
        # route; trying it before recursive decompositions prevents elementary
        # slot bodies from being hidden behind unrelated witness branches.
        for module in modules:
            pattern = module.manifest.contract
            if not pattern.inputs or pattern.slots:
                continue
            matched = pattern.producing(goal.contract.output)
            if matched is None or any(value not in universe for _, value in matched):
                continue
            free = tuple(sorted(pattern.variables - dict(matched).keys()))
            for values in product(universe, repeat=len(free)):
                if not spend():
                    return None
                binding = tuple(sorted((*matched, *zip(free, values, strict=True))))
                instance = pattern.instance(binding)
                choices = tuple(tuple(Given(typ, position) for position, available in
                                      enumerate(goal.contract.inputs) if typ == available)
                                for typ in instance.inputs)
                for arguments in product(*choices):
                    if not spend():
                        return None
                    route = Apply(module, arguments, binding=binding)
                    if valid(goal, route):
                        if key is not None:
                            memo[key] = route
                        return route
        if goal.required:
            route = fallback(goal, fuel)
            if route is not None and valid(goal, route):
                if key is not None:
                    memo[key] = route
                return route
        parent_path = stats.path
        for module in sorted(modules, key=lambda module: not (queries is not None and
                                                               module.manifest.witness_queries)):
            stats.path = (*parent_path, module.manifest.ref)
            pattern = module.manifest.contract
            if module.manifest.witness is None:
                continue
            matched = pattern.producing(goal.contract.output)
            if matched is None or any(value not in universe for _, value in matched):
                continue
            free = tuple(sorted(pattern.variables - dict(matched).keys()))
            for values in product(universe, repeat=len(free)):
                if not spend():
                    return None
                binding = tuple(sorted((*matched, *zip(free, values, strict=True))))
                expert = pattern.instance(binding)
                options = (None,) if hints is None else chain((None,), hints(module, expert, goal))
                for arguments in options:
                    if not spend():
                        return None
                    for split in decompositions(module.manifest, Request(goal, expert, arguments, agree), queries):
                        if not spend():
                            return None
                        children: list[Plan] = []
                        for child in (*split.inputs, *split.slots):
                            result = solve(child, fuel - 1)
                            if result is None:
                                break
                            children.append(result)
                        else:
                            count = len(split.inputs)
                            route = Apply(module, tuple(children[:count]), tuple(children[count:]), binding)
                            if valid(goal, route):
                                if key is not None:
                                    memo[key] = route
                                return route
        stats.path = parent_path
        route = None if goal.required else fallback(goal, fuel)
        if route is not None and valid(goal, route):
            if key is not None:
                memo[key] = route
            return route
        return None

    return solve(target, depth)
