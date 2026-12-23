"""Growing prototypes as it was in Python, to compare the native way with (§36.52 to §36.54)."""

from __future__ import annotations

import math
from collections import Counter
from collections.abc import Hashable, Sequence
from heapq import heappop, heappush
from typing import Any

from nca.abi import Module
from nca.effects import invoke_scoped
from nca.learning.discovery import Proposal
from nca.learning.projections import PrototypeEncoder, _centroid_training


def fit_prototype_features(measurement: Module, rows: Sequence[tuple[Any, ...]],
        labels: Sequence[Hashable], *, max_per_category: int, max_centroids: int,
        max_errors: int, encoding_cost: float, refinement_steps: int = 3,
        allocate_by_errors: bool = False,
        max_allocation_trials: int | None = None) -> list[Proposal]:
    """Grow prototype interfaces until empirical categorical ambiguity is small (§36.52).

    By default fit allowances 1..max_per_category, scoring modal labels per code.
    Stop at the first candidate with at most max_errors training mistakes, or
    before the conservative complete allocation (categories * allowance) exceeds
    max_centroids. No category is omitted to fit a budget. Duplicate centers can
    make actual models smaller than this allocation bound. Every fitted candidate
    remains available to downstream head fitting and independent selection.
    Stable observations and hashable labels are assumed; neither monotonic score
    improvement nor useful generalization is guaranteed. Budgets limit represented
    families, not total runtime/memory. No training samples or labels are retained.
    Optional allocate_by_errors (§36.53) increments just the eligible category
    with the most remaining modal training errors, ties by first occurrence.
    It reserves the sum of per-category allowances and stops if no error-bearing
    category can grow. This local heuristic can miss indirect improvements from
    growing a category with no current errors; all candidates still need selection.
    Optional max_allocation_trials (§36.54) enables bounded alternative allocation
    search with allocate_by_errors. Children may grow currently correct categories;
    frontier order uses parent error count, then grown-category errors and stable
    insertion order. Each allocation is fitted once. The bound counts all fits,
    including identical resulting models; it does not guarantee optimal allocation.
    """
    if any(type(n) is not int or n < 1 for n in (max_per_category, max_centroids)):
        raise ValueError("prototype growth budgets must be positive integers")
    if any(type(n) is not int or n < 0 for n in (max_errors, refinement_steps)):
        raise ValueError("error and refinement budgets must be nonnegative integers")
    if max_allocation_trials is not None and (
            type(max_allocation_trials) is not int or max_allocation_trials < 1
            or not allocate_by_errors):
        raise ValueError("allocation trial budget must be positive and requires error allocation")
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("prototype cost must be finite and nonnegative")
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("prototype growth needs aligned observations")
    contract = measurement.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("training row arity differs from contract")
    allowances = dict.fromkeys(labels, 1)
    order = tuple(allowances)
    seen = {tuple(allowances.values())}
    frontier: list[tuple[int, int, int, tuple[int, ...]]] = []
    serial = 0
    proposals = []
    while max(allowances.values()) <= max_per_category and sum(allowances.values()) <= max_centroids:
        centers, _ = _centroid_training(measurement, rows, labels, False, max_centroids,
                                         allowances, refinement_steps)
        encoder = PrototypeEncoder(measurement, tuple(dict.fromkeys(centers)), encoding_cost)
        proposals.append(Proposal(encoder, (encoder.constructor,)))
        counts: dict[int, Counter[Hashable]] = {}
        codes = tuple(invoke_scoped(encoder, *row) for row in rows)
        for code, label in zip(codes, labels, strict=True):
            counts.setdefault(code, Counter())[label] += 1
        modes = {code: histogram.most_common(1)[0][0] for code, histogram in counts.items()}
        errors = Counter(label for code, label in zip(codes, labels, strict=True)
                         if modes[code] != label)
        if sum(errors.values()) <= max_errors or (max_allocation_trials is not None
                                                  and len(proposals) >= max_allocation_trials):
            break
        if max_allocation_trials is not None:
            if sum(allowances.values()) < max_centroids:
                for label in order:
                    if allowances[label] >= max_per_category:
                        continue
                    child = dict(allowances)
                    child[label] += 1
                    state = tuple(child.values())
                    if state not in seen:
                        seen.add(state)
                        serial += 1
                        heappush(frontier, (sum(errors.values()), -errors[label], serial, state))
            if not frontier:
                break
            allowances = dict(zip(order, heappop(frontier)[-1], strict=True))
        elif allocate_by_errors:
            eligible = [label for label in allowances
                        if errors[label] and allowances[label] < max_per_category]
            if not eligible:
                break
            selected = max(eligible, key=lambda label: errors[label])
            allowances[selected] += 1
        else:
            allowances = {label: count + 1 for label, count in allowances.items()}
    return proposals
