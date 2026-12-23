"""Acquire arbitrary local experts where incumbent training failures concentrate."""

import math
from array import array
from collections import Counter
from collections.abc import Callable, Hashable, Iterator, Mapping, Sequence
from dataclasses import replace
from itertools import islice
from typing import Any

from nca import native
from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.learning.discovery import Proposal, _total_calls
from nca.learning import numeric
from nca.learning.numeric import (
    PartitionEncoder, RegionsEncoder, SplitTieBreak, midpoint_boundary, purity_tiebreak,
)
from nca.objects import Constructor


MeasurementProposer = Callable[
    [Sequence[tuple[Any, ...]], Sequence[Hashable], int], Sequence[Proposal]]
RegionalRefiner = Callable[[Module, Sequence[tuple[Any, ...]], Sequence[Any]], Sequence[Proposal]]
_MOST = 1 << 62
"""More than any count, for limits beyond the kernel's numbers."""
_REFUSALS = {**numeric.REFUSALS, "Unfitting": "learned measurements must preserve inputs, slots and relevance",
             "Foreign": "regional expert must preserve the external contract",
             "Costly": "regional costs must be finite and nonnegative"}
"""What the kernel's refusals mean."""
_NAMES = ("expert", "manifest", "cost", "contract")
"""The attributes that the kernel reads of proposals and experts."""


class RegionalPolicy:
    """One routing evaluation dispatches to a specialist or the incumbent."""

    def __init__(self, incumbent: Module, feature: Module,
                 specialists: Mapping[Hashable, Module], cost: float) -> None:
        contract = incumbent.manifest.contract
        specialists = dict(specialists)
        if any(module.manifest.contract != contract for module in specialists.values()):
            raise ValueError("regional expert must preserve the external contract")
        if replace(feature.manifest.contract, output=contract.output) != contract:
            raise ValueError("routing feature must preserve inputs, slots and relevance")
        manifests = (incumbent.manifest, feature.manifest,
                     *(module.manifest for module in specialists.values()))
        if any(not math.isfinite(m.cost) or m.cost < 0 for m in manifests) or (
                not math.isfinite(cost) or cost < 0):
            raise ValueError("regional costs must be finite and nonnegative")
        effects = (None if any(m.effects is None for m in manifests)
                   else frozenset().union(*(m.effects for m in manifests)))
        self.incumbent, self.feature, self.specialists = incumbent, feature, specialists
        self.overhead_cost = cost
        self.manifest = replace(incumbent.manifest, module_id="learned-regional-policy",
            cost=cost + sum(m.cost for m in manifests), calls=_total_calls(manifests),
            expected_calls=None, effects=effects)

    def invoke(self, *inputs: Any) -> Any:
        answers: list[Any] = []
        native.required("regions").answer_by_region(
            (invoke_scoped, self.incumbent, self.feature, self.specialists), inputs, answers)
        return answers[0]


class RegionalExpert(RegionalPolicy):
    """The single-region form, preserving its public fields and artifact factory."""

    def __init__(self, incumbent: Module, feature: Module, key: Hashable,
                 specialist: Module, cost: float) -> None:
        super().__init__(incumbent, feature, {key: specialist}, cost)
        self.key, self.specialist = key, specialist
        self.manifest = replace(self.manifest,
            module_id=f"{incumbent.manifest.module_id}/regional/{specialist.manifest.module_id}")


def _specialized(incumbent: Module, feature: Module, parts: Sequence[tuple[Hashable, Module]], cost: float) -> RegionalPolicy:
    """The incumbent with one or several experts for regions."""
    return RegionalExpert(incumbent, feature, *parts[0], cost) if len(parts) == 1 else RegionalPolicy(
        incumbent, feature, dict(parts), cost)


def _offered(told: Iterator[int], incumbent: Module, feature: Module, regions: Sequence[Hashable], experts: Sequence[Module],
             proposals: Sequence[Proposal], seeds: Sequence[int], cost: float, before: tuple[Constructor, ...]) -> list[Proposal]:
    """The proposals of the next offers that the kernel told, each a length and pairs of a region and an expert."""
    offers = [[(regions[region], number) for region, number in zip(*[islice(told, next(told))] * 2, strict=True)]
              for _ in range(next(told))]
    return [Proposal(_specialized(incumbent, feature, [(region, experts[number]) for region, number in offer], cost),
                     sum((proposals[seeds[number]].constructors + proposals[number].constructors for _, number in offer), before))
            for offer in offers]


def _preserves(contract: Contract, measurement: Module) -> bool:
    """Whether an expert takes what a contract does."""
    return replace(measurement.manifest.contract, output=contract.output) == contract


def propose_regional_experts(incumbent: Module, feature: Module,
        propose: Callable[[Sequence[tuple[Any, ...]], Sequence[Any]], Sequence[Proposal]],
        rows: Sequence[tuple[Any, ...]], labels: Sequence[Any],
        correct: Callable[[Any, Any], bool], *, max_regions: int,
        overhead_cost: float, max_combinations: int = 0,
        refine: RegionalRefiner | None = None, max_refinements: int = 0) -> list[Proposal]:
    """Train replacements in error-bearing regions using training rows only (§36.26).

    Rank by error count, ties by first occurrence; this is not optimal allocation.
    Pass the whole region, including successful controls, to the proposer. Its
    targets may be arbitrary objects, not just categories. Each returned expert
    becomes a separate whole-task candidate for discover's independent selection.
    Models, row payloads and feature keys must remain stable. No active library,
    saved package or risk certificate is changed by this in-memory proposal step.
    max_combinations optionally adds a training-ranked Cartesian prefix over all
    trainable selected regions (§36.31), without an exhaustive-search guarantee.
    Scoring uses original regional training targets only; ties prefer lower
    incremental declared cost then stable family order. An explicit fallback
    choice leaves each region with the incumbent; omit baseline/single choices
    already offered separately (§36.32). An optional refiner receives the best
    local seed only when training errors remain, up to max_refinements calls
    (§36.33). Perfect training fit is not a generalization claim. Held-out
    selection remains separate; callbacks own their internal work budgets.
    """
    if type(max_combinations) is not int or max_combinations < 0:
        raise ValueError("combination budget must be a nonnegative integer")
    if type(max_refinements) is not int or max_refinements < 0:
        raise ValueError("refinement budget must be a nonnegative integer")
    if max_refinements and refine is None:
        raise ValueError("a positive refinement budget requires a refiner")
    if type(max_regions) is not int or max_regions < 1:
        raise ValueError("region budget must be a positive integer")
    if not rows or len(rows) != len(labels):
        raise ValueError("regional training needs nonempty aligned rows and labels")
    if not math.isfinite(overhead_cost) or overhead_cost < 0:
        raise ValueError("regional overhead must be finite and nonnegative")
    contract = incumbent.manifest.contract
    if replace(feature.manifest.contract, output=contract.output) != contract:
        raise ValueError("routing feature must preserve inputs, slots and relevance")
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    kernel = native.required("regions")
    numbers: dict[Hashable, int] = {}
    experts, proposals = [incumbent], [Proposal(incumbent)]
    # In the order in which the kernel reads it (`RegionHeld`).
    caller = (invoke_scoped, correct, feature, numbers, tuple(map(tuple, rows)), tuple(rows), tuple(labels), propose, refine,
              experts, proposals, _NAMES, contract)
    try:
        told = iter(kernel.propose_experts(len(rows), min(max_regions, _MOST), min(max_combinations, _MOST),
                                           min(max_refinements, _MOST), caller))
    except kernel.RegionError as error:
        raise ValueError(_REFUSALS.get(error.variant, str(error))) from None
    seeds = list(islice(told, next(told)))
    return _offered(told, incumbent, feature, list(numbers), experts, proposals, seeds, overhead_cost, ())


def propose_failure_partitions(incumbent: Module, measurements: Sequence[Module],
        propose: Callable[[Sequence[tuple[Any, ...]], Sequence[Any]], Sequence[Proposal]],
        rows: Sequence[tuple[Any, ...]], labels: Sequence[Any],
        correct: Callable[[Any, Any], bool], *, max_measurements: int, max_regions: int,
        encoding_cost: float, overhead_cost: float,
        place_boundary: Callable[[float, float], float] | None = None,
        routing_regions: int = 2, tie_break: SplitTieBreak | None = None,
        max_combinations: int = 0, refine: RegionalRefiner | None = None,
        max_refinements: int = 0,
        routing_signal: Callable[[tuple[Any, ...], Any, Any], Hashable] | None = None,
        max_measurement_candidates: int | None = None,
        propose_measurements: MeasurementProposer | None = None
        ) -> list[Proposal]:
    """Learn routing cuts from training failures, then acquire task specialists (§36.27).

    Measurements are finite-float experts with the original external inputs.
    Auxiliary failure labels train only the router; specialists receive original
    task targets in their assigned regions. By default constant failure indicators
    yield no proposals. Optional routing_signal(row, prediction, target) supplies
    stable hashable auxiliary labels, once per training row including successes;
    it can distinguish failures even when all predictions are wrong (§36.35).
    Constant auxiliary labels or no failures still yield no proposals. The callback
    is not retained for inference. Its meaning and usefulness are caller supplied.
    Use inside discover's training callback. Inputs/models/scoring
    must remain stable; training may invoke the incumbent/measurements repeatedly.
    Without a measurement proposer this family learns scalar cuts only. An explicit
    routing_regions budget permits interval refinement (§36.28); tie_break is a
    pure secondary score over read-only label histograms, with modal accuracy primary.
    Each measurement search has its own max_refinements call budget.
    Optional max_measurement_candidates bounds a larger screening prefix: rank
    fitted routers by training modal signal accuracy, ties in supplied order,
    then train specialists for at most max_measurements routers (§36.37).
    Without screening, the original prefix allocation is preserved. Screening
    may invoke measurements again and assumes stable observations; it does not
    claim that signal accuracy predicts task improvement.
    Optional propose_measurements(rows, signals, remaining_budget) learns scalar
    measurement proposals (§36.39). Fixed measurements consume the prefix first;
    only remaining candidate slots are requested and retained. The callback owns
    its computation budget, sees training data only, and supplies constructors
    that accompany selected routers. No-error or constant-signal samples skip it.
    """
    if type(max_combinations) is not int or max_combinations < 0:
        raise ValueError("combination budget must be a nonnegative integer")
    if type(max_refinements) is not int or max_refinements < 0:
        raise ValueError("refinement budget must be a nonnegative integer")
    if max_refinements and refine is None:
        raise ValueError("a positive refinement budget requires a refiner")
    if any(type(n) is not int or n < 1 for n in (max_measurements, max_regions, routing_regions)):
        raise ValueError("measurement and region budgets must be positive integers")
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("failure partition training needs at least two aligned rows")
    if any(not math.isfinite(c) or c < 0 for c in (encoding_cost, overhead_cost)):
        raise ValueError("failure partition costs must be finite and nonnegative")
    if max_measurement_candidates is not None and (
            type(max_measurement_candidates) is not int or max_measurement_candidates < 1):
        raise ValueError("measurement candidate budget must be a positive integer")
    contract = incumbent.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    budget = max_measurements if max_measurement_candidates is None else max_measurement_candidates
    tried = list(measurements[:budget])
    if not all(_preserves(contract, measurement) for measurement in tried):
        raise ValueError("measurements must preserve inputs, slots and relevance")
    kernel, inputs = native.required("regions"), tuple(map(tuple, rows))
    learned, names, boundaries = [Proposal(measurement) for measurement in tried], [], []  # type: ignore[var-annotated]
    ranking = 0 if tie_break is None else 1 if tie_break is purity_tiebreak else 2
    placing = 0 if place_boundary is None else 1 if place_boundary is midpoint_boundary else 2
    limits = array("q", [min(budget, _MOST), min(max_measurements, _MOST), max_measurement_candidates is not None,
                         min(routing_regions, _MOST), ranking, placing, min(max_regions, _MOST), min(max_combinations, _MOST),
                         min(max_refinements, _MOST)])
    experts, proposals = [incumbent], [Proposal(incumbent)]
    # In the orders in which the kernel reads them (`RoutingHeld`, `FittingHeld`, `RegionHeld`).
    routing = (invoke_scoped, correct, incumbent, inputs, tuple(rows), tuple(labels), routing_signal, [], {}, names,
               propose_measurements, tried, learned, _preserves, contract, float, "expert")
    fitting = (None, None, None, float, names, Counter, tie_break, place_boundary)
    proposing = (invoke_scoped, correct, None, None, inputs, tuple(rows), tuple(labels), propose, refine, experts, proposals,
                 _NAMES, contract)
    try:
        told = iter(kernel.route_experts(len(rows), len(tried), limits, routing, fitting, proposing, boundaries))
    except kernel.RoutingError as error:
        raise ValueError(_REFUSALS.get(error.variant, str(error))) from None
    seeds, placed, offered = list(islice(told, next(told))), iter(boundaries), []  # type: ignore[var-annotated]
    for number in told:
        cuts = tuple(islice(placed, next(told)))
        encoder = (PartitionEncoder(tried[number], cuts[0], encoding_cost) if routing_regions == 2
                   else RegionsEncoder(tried[number], cuts, encoding_cost))
        offered.extend(_offered(told, incumbent, encoder, range(len(cuts) + 1), experts, proposals, seeds, overhead_cost,
                                (*learned[number].constructors, encoder.constructor)))
    return offered
