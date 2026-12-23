"""Cost-optimal planning.

``plan_min`` mirrors ``NCA.planMin`` (``lean/NCA/Planning/MinCost.lean``): at every type
it keeps the cheapest candidate plan, where a plan's cost is the sum of its
invocations' declared costs and a ``map`` body is charged once per element of
a sequence of assumed length ``length``. It is proved sound (well-typed, with
the reported cost) and optimal against every searchable plan within the depth
bound (``NCA.planMin_sound``, ``NCA.planMin_optimal``).

``plan_pareto`` extends the recursion to two additive objectives, cost and an
error bound (the union bound of ``NCA.composition_error_le_sum``: a plan's
error is at most the sum of its invocations' failure rates). It keeps every
non-dominated (cost, error) pair at each type, so the cheapest plan meeting an
error target can be selected exactly. It mirrors ``NCA.planPareto``
(``lean/NCA/Planning/Pareto.lean``): every option is a well-typed plan with its reported
cost and error bound, every searchable plan within the depth bound is
dominated by an option, and so ``cheapest_within`` is exact
(``NCA.planPareto_sound``, ``NCA.planPareto_cover``, ``NCA.planPareto_within``).

Higher-order experts (§20) fill their slots with plans for sub-goals from the
slots' inputs. A filling is charged once per call: ``κ + Σ νᵢ · cost(fᵢ) +
Σ cost(argⱼ)``, with ``νᵢ`` the declared worst-case calls, or the expected
calls with ``expected=True``. Cost is monotone in every filling's cost
(``NCA.HPlan.cost_mono``), so cheapest fillings make cheapest plans, and a
filling's frontier scaled by ``νᵢ`` is the frontier of its contribution.
Polymorphic contracts are costed at every instance the planner can apply:
the one a ground goal selects and, for free variables, each instance pattern
search determines, so both planners are exact over those instances, and
``map`` sources include the sequences polymorphic producers make.

An expert whose error depends on its fillings jointly (a cascade) may declare
``assess(fillings) -> (cost, error)``, giving their contribution from audit
data; the Pareto planner then combines frontier fillings with it. That is
exact when the assessment is monotone in each filling's cost and error.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from itertools import starmap
from typing import Any

from nca.abi import Manifest, Module, TypeId
from nca.planner import Plan
from nca.planner.route_planner import RoutePlanner


def slot_calls(manifest: Manifest, length: int, expected: bool = False) -> list[float]:
    """Calls per invocation to each slot: declared worst case, or expected."""
    calls = manifest.calls
    if expected and manifest.expected_calls is not None:
        calls = manifest.expected_calls
    return [c.at(length) for c in calls]


def plan_min(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
             length: int, fuel: int = 8, expected: bool = False,
             required: frozenset[int] = frozenset()) -> tuple[Plan, float] | None:
    """The cheapest plan for ``goal`` and its cost (the first among equal costs)
    that uses every available input whose position is in ``required``."""
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return None
    found = RoutePlanner.available(modules).priced(available, goal, fuel, required, length, expected)
    return found[0][:2] if found else None


@dataclass(frozen=True)
class Option:
    plan: Plan
    cost: float
    error: float


def _assessment(module: Any, fillings: Iterable[tuple[Plan, float, float]]) -> tuple[float, float]:
    cost, error = module.assess(tuple(starmap(Option, fillings)))
    return cost, error


def plan_pareto(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
                length: int, errors: Mapping[str, float] | Callable[[Module], float | None],
                fuel: int = 8, expected: bool = False,
                required: frozenset[int] = frozenset()) -> list[Option]:
    """All non-dominated (cost, error bound) plans for ``goal``.

    ``errors`` maps a module's manifest ref to its per-invocation failure rate
    (absent means 0), or is a function giving a module's rate, ``None`` if it
    is unknown; a module with an unknown rate is not used, since no plan
    through it has an error bound (§31.4). A negative rate counts as unknown. Both objectives are additive over invocations, with map
    bodies counted ``length`` times, so combining the frontiers of sub-goals
    and discarding dominated results yields the exact frontier. Every plan
    uses the available inputs whose positions are in ``required``.

    Native search asks for each module's rate once. Supply rates valid for this
    length. Ask a kept RoutePlanner for many lengths, rates or requests at once.
    """
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return []
    rates = map(errors if callable(errors) else (lambda m: errors.get(m.manifest.ref, 0.0)), modules)
    return list(starmap(Option, RoutePlanner.available(modules).priced(
        available, goal, fuel, required, length, expected, [math.nan if rate is None else rate for rate in rates],
        judged=[place for place, module in enumerate(modules) if getattr(module, "assess", None) is not None],
        judge=_assessment)))


def cheapest_within(frontier: Sequence[Option], max_error: float) -> Option | None:
    """The cheapest option whose error bound is at most ``max_error``."""
    return next((o for o in frontier if o.error <= max_error), None)
