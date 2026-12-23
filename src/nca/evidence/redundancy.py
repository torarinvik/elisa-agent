"""Majority over redundant routes (THEORY §31.7).

A route's risk grows with its depth (§31), since any failing expert spoils it.
``disjoint_routes`` plans up to ``count`` routes that share no expert, except
those ``shared`` admits (for example ones that never fail), and ``vote`` runs
them all and answers what more than half agree on, abstaining otherwise. With
``t = ⌈k/2⌉`` of ``k`` routes, the vote is correct unless ``t`` of them
fail (``NCA.vote_correct``), so if their failures are independent its risk is
at most the ``t``-th elementary symmetric polynomial of their risks
(``NCA.vote_risk``, ``vote_risk``). This can support reliability amplification
under its joint-failure hypothesis. Independence is an assumption about
the joint failures on the distribution of use; disjoint experts or separate
training data alone do not establish it. ``dependent_vote_risk`` instead
uses marginal bounds without assuming independence.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Any

from nca import native
from nca.abi import Message, Module, TypeId
from nca.evidence.alternatives import numbered
from nca.planner import Plan, plan
from nca.runtime import BudgetExceeded, Resolver, UnresolvedRequest, execute
from nca.runtime.columns import columns_of
from nca.workspace import Workspace


def _never(module: Module) -> bool:
    return False


def disjoint_routes(modules: Sequence[Module], available: Sequence[TypeId], goal: TypeId,
                    count: int, fuel: int = 8,
                    shared: Callable[[Module], bool] = _never) -> list[Plan]:
    """Up to ``count`` routes to ``goal``, planned greedily, no two using the
    same expert unless ``shared`` admits it."""
    remaining = list(modules)
    routes: list[Plan] = []
    while len(routes) < count:
        route = plan(remaining, available, goal, fuel)
        if route is None:
            break
        routes.append(route)
        used = {id(m) for m in columns_of(route).modules if not shared(m)}
        if not used:
            break
        remaining = [m for m in remaining if id(m) not in used]
    return routes


def threshold(routes: int) -> int:
    """The fewest failing routes that can spoil a vote over ``routes``."""
    return (routes + 1) // 2


@dataclass(frozen=True)
class Vote:
    answer: Any
    """The value more than half the routes produced, or ``None``."""
    agreeing: int
    routes: int


def route_answers(routes: Sequence[Plan], inputs: Mapping[TypeId, Message] | Sequence[Message], budget: int,
                  resolver: Resolver | None = None) -> tuple[list[Any], array[int]]:
    """The distinct answers of routes, and the place among them of each answer, without those of refused routes."""
    values: list[Any] = []
    for route in routes:
        try:
            values.append(execute(route, inputs, Workspace(), budget, resolver).payload)
        except (BudgetExceeded, UnresolvedRequest):
            continue
    return numbered(values)


def vote(routes: Sequence[Plan], inputs: Mapping[TypeId, Message] | Sequence[Message],
         budget: int, resolver: Resolver | None = None) -> Vote:
    """Run routes and answer a strict majority; runtime refusals abstain.

    Abstentions remain in the denominator. Values without a canonical digest
    are compared by equality.
    """
    distinct, numbers = route_answers(routes, inputs, budget, resolver)
    answer, agreeing = native.required("judging").majority_answer(numbers, len(routes))
    return Vote(None if answer < 0 else distinct[answer], agreeing, len(routes))


def vote_risk(risks: Sequence[float]) -> float:
    """A bound on the probability that a vote over routes with these
    independent risks is wrong or abstains: ``e_t(risks)`` for
    ``t = threshold(len(risks))``, capped at 1."""
    return float(native.required("stats").vote_risk_independent(_risk_values(risks)))


def upper_float(bound: Fraction) -> float:
    """The least double that is not below a rational."""
    value = float(bound)
    return math.nextafter(value, math.inf) if Fraction(value) < bound else value


def _risk_values(risks: Sequence[float]) -> array[float]:
    """The risks as doubles, a rational that is none rounded up."""
    values = array("d", (risk if type(risk) is float else upper_float(Fraction(risk)) if math.isfinite(risk) else math.nan
                         for risk in risks))
    if any(not 0 <= value <= 1 for value in values):
        raise ValueError("route risks must be finite and between zero and one")
    return values


def dependent_vote_risk(risks: Sequence[float]) -> float:
    """Conservative majority risk from marginal bounds, with arbitrary dependence.

    For each r < threshold, omit the r largest risks. A failing vote requires
    at least threshold-r failures among the remaining routes; Markov gives
    sum(remaining risks)/(threshold-r). Return the smallest such bound, capped
    at one. Exact rational evaluation and upward conversion avoid understating
    the bound for the supplied floating-point risks. No amplification from
    independent failures is claimed. Empty votes always abstain.
    """
    return float(native.required("stats").vote_risk_dependent(_risk_values(risks)))
