"""What a library lacks as Python searched for it, by which the kernel's search and repair are tested (THEORY §20.9)."""

from __future__ import annotations

import math
from collections import deque
from collections.abc import Callable, Sequence
from itertools import combinations_with_replacement

from nca.abi import Contract, Module, TypeId, variables_of
from nca.planner import plan
from nca.planner.gaps import Acquire, Founder, Gap, Repaired, _Missing, medium


def grow(modules: Sequence[Module], hub: TypeId, candidates: Sequence[TypeId],
         acquire: Acquire) -> tuple[list[Module], int]:
    """The experts connecting ``candidates`` into the medium ``hub`` that
    ``acquire`` supplies, asked again after every pass that adds a member, and
    the number of requests made."""
    added: list[Module] = []
    requests = 0
    while True:
        members = {m.manifest.contract.inputs[0] for m in (*modules, *added)
                   if m.manifest.contract.output == hub}
        before = len(added)
        for candidate in candidates:
            if candidate in members or candidate == hub:
                continue
            requests += 1
            supplied = acquire(Contract((candidate,), hub))
            if supplied is not None:
                added += (supplied,) if not isinstance(supplied, Sequence) else supplied
                members.add(candidate)
        if len(added) == before:
            return added, requests


def producible(modules: Sequence[Module], available: Sequence[TypeId]) -> list[TypeId]:
    """Types reachable from ``available`` through ground experts without slots,
    in the order they are first reached."""
    found = list(dict.fromkeys(available))
    known = set(found)
    changed = True
    while changed:
        changed = False
        for module in modules:
            contract = module.manifest.contract
            if not _ground(contract) or contract.output in known or not set(contract.inputs) <= known:
                continue
            found.append(contract.output)
            known.add(contract.output)
            changed = True
    return found


def gaps(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
         fuel: int, arity: int, required: frozenset[int]) -> list[Gap]:
    if plan(modules, available, goal, fuel, required) is not None:
        return []
    sources = producible(modules, available)
    consumed = dict.fromkeys(t for m in modules for t in m.manifest.contract.inputs
                             if not variables_of(t))
    targets = [t for t in (goal, *consumed) if t not in sources or required]
    found = []
    for target in dict.fromkeys(targets):
        if plan(modules, (*available, target), goal, fuel) is None:
            continue
        for size in range(1, arity + 1):
            for inputs in combinations_with_replacement(sources, size):
                contract = Contract(inputs, target)
                route = plan((*modules, _Missing(contract)), available, goal, fuel, required)
                if route is not None:
                    found.append(Gap(contract, route))
    found.sort(key=lambda gap: len(gap.contract.inputs))
    return found


def _ground(contract: Contract) -> bool:
    return not contract.slots and not contract.variables


def fewest_missing(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId, missing: int,
                   refused: frozenset[tuple[TypeId, TypeId]]) -> list[tuple[TypeId, TypeId]] | None:
    known = set(producible(modules, available))
    universe = list(dict.fromkeys([*available, goal, *(
        t for m in modules if _ground(m.manifest.contract)
        for t in (*m.manifest.contract.inputs, m.manifest.contract.output))]))
    steps: dict[TypeId, list[TypeId]] = {}
    for module in modules:
        contract = module.manifest.contract
        if not _ground(contract):
            continue
        for k, source in enumerate(contract.inputs):
            if all(t in known for j, t in enumerate(contract.inputs) if j != k):
                steps.setdefault(source, []).append(contract.output)
    distance = dict.fromkeys(available, 0)
    previous: dict[TypeId, tuple[TypeId, bool]] = {}
    queue = deque(dict.fromkeys(available))
    while queue:
        here = queue.popleft()
        for there in steps.get(here, ()):
            if distance.get(there, missing + 1) > distance[here]:
                distance[there], previous[there] = distance[here], (here, False)
                queue.appendleft(there)
        if distance[here] < missing:
            for there in universe:
                if (there != here and (here, there) not in refused
                        and distance.get(there, missing + 1) > distance[here] + 1):
                    distance[there], previous[there] = distance[here] + 1, (here, True)
                    queue.append(there)
    if goal not in distance:
        return None
    path, here = [], goal
    while here in previous:
        source, new = previous[here]
        if new:
            path.append((source, here))
        here = source
    return path[::-1]


def ranked(found: Sequence[Gap], priority: Callable[[Contract], float] | None) -> list[Gap]:
    if priority is None:
        return list(found)
    scores = [float(priority(gap.contract)) for gap in found]
    if not all(math.isfinite(score) for score in scores):
        raise ValueError("gap priorities must be finite")
    return [gap for _, gap in sorted(zip(scores, found), key=lambda item: item[0], reverse=True)]


def repair(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId, acquire: Acquire, attempts: int,
           missing: int = 1, fuel: int = 8, *, media: Sequence[TypeId] | None = None, arity: int = 1,
           priority: Callable[[Contract], float] | None = None, required: frozenset[int] = frozenset()) -> Repaired | None:
    acquired: list[Module] = []
    requests = 0
    held = list(modules)
    if media is not None and plan(held, available, goal, fuel) is None:
        existing = {m.hub for m in modules if isinstance(m, Founder)}
        if not any(plan(held, (hub,), goal, fuel) for hub in existing):
            constructor, into, out = medium(goal)
            grown, requests = grow((*modules, into, out), constructor.type(), media, acquire)
            acquired += [into, out, *grown]
            held += acquired
    refused: set[Contract] = set()
    while True:
        route = plan(held, available, goal, fuel, required)
        if route is not None:
            return Repaired(tuple(acquired), route, requests)
        unary = frozenset((c.inputs[0], c.output) for c in refused if len(c.inputs) == 1)
        by_itself = arity > 1 or priority is not None or bool(required)
        path = [] if missing == 1 and by_itself else [
            Contract((a,), b) for a, b in fewest_missing(held, available, goal, missing, unary) or ()]
        if not path and by_itself:
            path = next(([gap.contract] for gap in ranked(gaps(held, available, goal, fuel, arity, required), priority)
                         if gap.contract not in refused), [])
        if not path:
            return None
        for contract in path:
            if requests >= attempts:
                return None
            requests += 1
            supplied = acquire(contract)
            if supplied is None:
                refused.add(contract)
                break
            more = list(supplied) if isinstance(supplied, Sequence) else [supplied]
            acquired += more
            held += more
