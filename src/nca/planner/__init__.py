"""Symbolic capability planners.

The depth-bounded search of the kernel (``native/planner``) finds what ``NCA.plan`` finds
(``lean/NCA/Planning/Planner.lean``). ``plan`` tries increasing depths, as in ``NCA.planShallow``. ``plan_stable``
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

from typing import Sequence

from nca.abi import Module, TypeId
from nca.planner.graph_witness import MapPlanner as MapPlanner
from nca.planner.route_planner import (
    plan_batch as plan_batch,
    ProducerIndex as ProducerIndex,
    PlannedPrices as PlannedPrices,
    PlannedRoutes as PlannedRoutes,
    RoutePlanner as RoutePlanner,
    RouteRequests as RouteRequests,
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
    UnsupportedContract as UnsupportedContract,
)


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
    return plan_indexed(ProducerIndex(modules), available, goal, fuel, required)


def plan_indexed(
    index: ProducerIndex,
    available: Sequence[TypeId],
    goal: TypeId,
    fuel: int = 8,
    required: frozenset[int] = frozenset(),
) -> Plan | None:
    """``plan`` over an index that is kept, to which modules may be added between requests."""
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return None
    return index.planner.shallow(available, goal, fuel, required)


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


def plan_stable_indexed(
    index: ProducerIndex,
    available: Sequence[TypeId],
    goal: TypeId,
    fuel: int = 8,
    required: frozenset[int] = frozenset(),
) -> Plan | None:
    """Find the least feasible prefix, then its shallowest witness.

    A route found earlier on the same index is returned as it is: installing
    modules never changes a route (``NCA.planShallowStable_append``).
    """
    if fuel <= 0 or any(not 0 <= i < len(available) for i in required):
        return None
    return index.planner.stable(available, goal, fuel, required)[1]
