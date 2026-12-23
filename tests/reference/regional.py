"""Proposing experts for the regions of an expert's errors as it was in Python, to compare the native way with."""

from __future__ import annotations

import math
from collections.abc import Callable, Hashable, Iterator, Sequence
from dataclasses import replace
from heapq import heappop, heappush
from typing import Any

from nca.abi import Module
from nca.effects import invoke_scoped
from nca.learning.discovery import Proposal
from nca.learning.regional import RegionalExpert, RegionalPolicy, RegionalRefiner


def _ranked_combinations(families: Sequence[Sequence[tuple[int, Proposal | None]]],
                         limit: int) -> Iterator[tuple[Proposal | None, ...]]:
    """Best-first product; None is fallback with zero incremental wiring cost."""
    if not families or any(not family for family in families):
        return

    def priority(indices: tuple[int, ...]) -> tuple[int, float, tuple[int, ...]]:
        chosen = [family[index] for family, index in zip(families, indices, strict=True)]
        return (-sum(score for score, _ in chosen),
                sum(0.0 if candidate is None else candidate.expert.manifest.cost
                    for _, candidate in chosen), indices)

    initial = (0,) * len(families)
    pending, seen = [priority(initial)], {initial}
    for step in range(limit):
        if not pending:
            break
        _, _, indices = heappop(pending)
        yield tuple(family[index][1] for family, index in zip(families, indices, strict=True))
        if step + 1 == limit:
            return
        for axis, family in enumerate(families):
            if indices[axis] + 1 >= len(family):
                continue
            neighbor = indices[:axis] + (indices[axis] + 1,) + indices[axis + 1:]
            if neighbor not in seen:
                seen.add(neighbor)
                heappush(pending, priority(neighbor))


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
    groups: dict[Hashable, list[int]] = {}
    errors: dict[Hashable, int] = {}
    for index, (row, target) in enumerate(zip(rows, labels, strict=True)):
        key = invoke_scoped(feature, *row)
        groups.setdefault(key, []).append(index)
        errors[key] = errors.get(key, 0) + int(not correct(invoke_scoped(incumbent, *row), target))
    selected = sorted((key for key in groups if errors[key]), key=lambda key: -errors[key])
    proposals = []
    alternatives = []
    refinement_calls = 0
    for key in selected[:max_regions]:
        indices = groups[key]
        subset, targets = tuple(rows[i] for i in indices), tuple(labels[i] for i in indices)
        local = tuple(propose(subset, targets))
        for candidate in local:
            expert = RegionalExpert(incumbent, feature, key, candidate.expert, overhead_cost)
            proposals.append(Proposal(expert, candidate.constructors))
        if refine is not None and refinement_calls < max_refinements:
            seeds = [(len(indices) - errors[key], Proposal(incumbent))]
            seeds.extend((sum(bool(correct(invoke_scoped(candidate.expert, *row), target))
                              for row, target in zip(subset, targets, strict=True)), candidate)
                         for candidate in local if candidate.expert is not incumbent)
            successes, seed = min(seeds, key=lambda item: (-item[0], item[1].expert.manifest.cost))
            if successes < len(indices):
                refinement_calls += 1
                extra = tuple(Proposal(p.expert, seed.constructors + p.constructors, p.package)
                              for p in refine(seed.expert, subset, targets))
                for candidate in extra:
                    expert = RegionalExpert(incumbent, feature, key, candidate.expert, overhead_cost)
                    proposals.append(Proposal(expert, candidate.constructors))
                local += extra
        if local:
            alternatives.append((key, local))
    if len(alternatives) > 1 and max_combinations:
        keys = tuple(key for key, _ in alternatives)
        ranked = []
        for key, family in alternatives:
            scores: list[tuple[int, Proposal | None]] = [
                (sum(bool(correct(invoke_scoped(candidate.expert, *rows[i]), labels[i]))
                     for i in groups[key]), candidate) for candidate in family
                if candidate.expert is not incumbent]
            scores.append((len(groups[key]) - errors[key], None))
            scores.sort(key=lambda item: (-item[0],
                0.0 if item[1] is None else item[1].expert.manifest.cost, item[1] is not None))
            ranked.append(scores)
        # Empty/single-specialist assignments are already offered separately.
        skipped_bound = 1 + sum(len(family) - 1 for family in ranked)
        emitted = 0
        for choice in _ranked_combinations(ranked, max_combinations + skipped_bound):
            active = [(key, candidate) for key, candidate in zip(keys, choice, strict=True)
                      if candidate is not None]
            if len(active) < 2:
                continue
            policy = RegionalPolicy(incumbent, feature,
                                     {key: candidate.expert for key, candidate in active},
                                     overhead_cost)
            constructors = tuple(constructor for _, candidate in active
                                 for constructor in candidate.constructors)
            proposals.append(Proposal(policy, constructors))
            emitted += 1
            if emitted == max_combinations:
                break
    return proposals
