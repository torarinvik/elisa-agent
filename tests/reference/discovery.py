"""Proposing experts from labelled cases and choosing among them as it was in Python, to compare the native way with."""

from __future__ import annotations

import math
from collections import Counter, deque
from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import replace
from itertools import combinations
from typing import Any

from nca.abi import Calls, Manifest, Module
from nca.effects import invoke_scoped
from nca.learning.discovery import (Corrected, Discovery, FeatureTree, JointFeature, Proposal, Trial, _Decision,
                                    _total_calls)
from signs_reference import sign_probability


def joint_features(features: Sequence[Module], *, max_size: int, limit: int,
                   pair_cost: float) -> list[Module]:
    """Enumerate nonempty feature subsets, smallest first, up to explicit bounds.

    Singletons preserve the supplied order. Larger subsets use index order and
    left-associated pairs, deriving structural interfaces automatically (§36.5).
    Feed the result to propose_decoders within the training callback. A limit
    truncates search deterministically; it does not establish exhaustiveness.
    All supplied features must share inputs, slots and relevance. Repeated
    evaluation is intentional; no purity or cacheability is inferred.
    """
    if max_size < 1 or limit < 1:
        raise ValueError("joint search bounds must be positive")
    if not math.isfinite(pair_cost) or pair_cost < 0:
        raise ValueError("pair cost must be finite and nonnegative")
    features = tuple(features)
    if features and any(replace(f.manifest.contract, output=features[0].manifest.contract.output)
                        != features[0].manifest.contract for f in features):
        raise ValueError("joint features must share inputs, slots and relevance")
    candidates = []
    for size in range(1, min(max_size, len(features)) + 1):
        for subset in combinations(features, size):
            feature = subset[0]
            for other in subset[1:]:
                feature = JointFeature(feature, other, pair_cost)
            candidates.append(feature)
            if len(candidates) == limit:
                return candidates
    return candidates


def state(tree: FeatureTree, *inputs: Any) -> _Decision:
    """The node of a tree that a case comes to."""
    node = tree.root
    while node.feature is not None:
        key = invoke_scoped(tree.features[node.feature], *inputs)
        child = node.children.get(key)
        if child is None:
            return node
        node = child
    return node


def train_tree(incumbent: Module, features: Sequence[Module],
               rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
               max_nodes: int, overhead_cost: float, lookahead: int = 1,
               lookahead_budget: int | None = None,
               refine: Callable[[Sequence[tuple[Any, ...]], Sequence[Hashable]],
                                Sequence[Module]] | None = None) -> FeatureTree:
    """Fit a breadth-first categorical feature tree on training data only (§36.6).

    Splits maximize projected modal successes, then minimize projected declared
    feature cost, then use feature order. No gain is required, allowing
    interactions. Each feature is used at most once per path.
    The node budget includes leaves; a split is admitted only if all its children
    fit. No global optimality, generalization, persistence or calibration is
    claimed. Fixed features and stable, hashable keys/labels are assumptions.
    Declared cost and slot calls conservatively sum all features used anywhere
    in the tree, plus the caller's whole-tree overhead bound. Horizons above one
    require an explicit projection-state budget (§36.7). Exhaustion falls back
    to modal leaves during projection and is reported on the returned tree.
    Projection does not optimize allocation of the global final-node budget.
    An optional trainer can propose new features on each unresolved training
    subset (§36.15). They are scoped to that subtree. Projection uses only
    already fitted features; samples and fitted experts must remain stable.
    """
    if max_nodes < 1 or not rows or len(rows) != len(labels):
        raise ValueError("tree training needs a positive node budget and aligned nonempty data")
    if not math.isfinite(overhead_cost) or overhead_cost < 0:
        raise ValueError("tree overhead must be finite and nonnegative")
    if lookahead < 1 or (lookahead_budget is not None and lookahead_budget < 1):
        raise ValueError("lookahead and its work budget must be positive")
    if lookahead > 1 and lookahead_budget is None:
        raise ValueError("lookahead above one needs an explicit work budget")
    contract = incumbent.manifest.contract
    features, rows, labels = list(features), tuple(rows), tuple(labels)
    if any(len(row) != len(contract.slots) + len(contract.inputs) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    def validate(feature: Module) -> None:
        manifest = feature.manifest
        if replace(manifest.contract, output=contract.output) != contract:
            raise ValueError("features must preserve inputs, slots and relevance")
        if not math.isfinite(manifest.cost) or manifest.cost < 0 or any(
                not math.isfinite(c.fixed) or not math.isfinite(c.per_element)
                or c.fixed < 0 or c.per_element < 0 for c in manifest.calls):
            raise ValueError("feature costs and slot counts must be finite and nonnegative")
    for feature in features:
        validate(feature)
    values: list[Sequence[Any] | Mapping[int, Any]] = [
        tuple(invoke_scoped(feature, *row) for row in rows) for feature in features]

    def groups_for(indices: tuple[int, ...], feature: int) -> dict[Hashable, list[int]]:
        groups: dict[Hashable, list[int]] = {}
        for i in indices:
            groups.setdefault(values[feature][i], []).append(i)
        return groups

    expanded, exhausted = 0, False
    projections: dict[tuple[tuple[int, ...], tuple[int, ...], int], tuple[int, float]] = {}

    def project(indices: tuple[int, ...], available: tuple[int, ...],
                depth: int) -> tuple[int, float]:
        nonlocal expanded, exhausted
        key = indices, available, depth
        if key in projections:
            return projections[key]
        modal = Counter(labels[i] for i in indices).most_common(1)[0][1]
        best = modal, 0.0
        if depth == 0 or modal == len(indices) or not available:
            return best
        if expanded >= (lookahead_budget or 0):
            exhausted = True
            return best
        expanded += 1
        for feature in available:
            groups = groups_for(indices, feature)
            if len(groups) < 2:
                continue
            others = tuple(f for f in available if f != feature)
            children = [project(tuple(group), others, depth - 1) for group in groups.values()]
            score = sum(child[0] for child in children)
            effort = features[feature].manifest.cost * len(indices) + sum(c[1] for c in children)
            if (score, -effort) > (best[0], -best[1]):
                best = score, effort
        projections[key] = best
        return best

    root_counts = Counter(labels)
    root = _Decision(root_counts.most_common(1)[0][0], tuple(root_counts.items()))
    pending = deque([(root, tuple(range(len(rows))), tuple(range(len(features))))])
    remaining, used = max_nodes - 1, set()
    while pending:
        node, indices, available = pending.popleft()
        if len({labels[i] for i in indices}) == 1 or remaining < 2:
            continue
        if refine is not None:
            acquired = tuple(refine(tuple(rows[i] for i in indices),
                                    tuple(labels[i] for i in indices)))
            for feature in acquired:
                validate(feature)
            new_indices = tuple(range(len(features), len(features) + len(acquired)))
            for feature in acquired:
                values.append({i: invoke_scoped(feature, *rows[i]) for i in indices})
            features.extend(acquired)
            available += new_indices
        best: tuple[int, dict[Hashable, list[int]]] | None = None
        best_rank: tuple[int, float] = (-1, 0)
        for feature in available:
            groups = groups_for(indices, feature)
            if not 1 < len(groups) <= remaining:
                continue
            others = tuple(f for f in available if f != feature)
            children = [project(tuple(group), others, lookahead - 1) for group in groups.values()]
            score = sum(child[0] for child in children)
            effort = features[feature].manifest.cost * len(indices) + sum(c[1] for c in children)
            rank = score, -effort
            if rank > best_rank:
                best, best_rank = (feature, groups), rank
        if best is None:
            continue
        feature, groups = best
        node.feature = feature
        used.add(feature)
        remaining -= len(groups)
        for key, group in groups.items():
            counts = Counter(labels[i] for i in group)
            child = _Decision(counts.most_common(1)[0][0], tuple(counts.items()))
            node.children[key] = child
            pending.append((child, tuple(group), tuple(f for f in available if f != feature)))
    manifests = [features[i].manifest for i in sorted(used)]
    effects = (None if any(m.effects is None for m in manifests)
               else frozenset().union(*(m.effects for m in manifests)))
    manifest = Manifest("learned-feature-tree", "1", contract,
                        cost=overhead_cost + sum(m.cost for m in manifests),
                        calls=(_total_calls(manifests) if manifests else
                               tuple(Calls() for _ in contract.slots)), effects=effects)
    return FeatureTree(features, root, manifest, projection_states=expanded,
                       projection_exhausted=exhausted)


def propose_corrections(incumbent: Module, features: Sequence[Module],
                        rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
                        correction_cost: float, preserve_successes: bool = False) -> list[Proposal]:
    """Fit only feature regions improving on incumbent training accuracy (§36.12).

    Use inside discover's training callback. Equality defines correctness here;
    keys/labels must be stable and hashable. Unseen keys retain the incumbent.
    Empty corrections yield no proposal. Cost and slot declarations include
    both experts conservatively; no persistence or risk certificate is claimed.
    With preserve_successes, reject a key's constant correction if it would
    break any incumbent-successful training example in that key. This is a
    finite retained-control guarantee, not a claim about unseen inputs.
    """
    if not rows or len(rows) != len(labels):
        raise ValueError("correction training needs aligned nonempty rows and labels")
    if not math.isfinite(correction_cost) or correction_cost < 0:
        raise ValueError("correction cost must be finite and nonnegative")
    contract = incumbent.manifest.contract
    features = tuple(features)
    if any(len(row) != len(contract.slots) + len(contract.inputs) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    if any(replace(f.manifest.contract, output=contract.output) != contract for f in features):
        raise ValueError("features must preserve inputs, slots and relevance")
    baseline = [invoke_scoped(incumbent, *row) == label for row, label in zip(rows, labels, strict=True)]
    proposals = []
    for feature in features:
        counts: dict[Hashable, Counter[Hashable]] = {}
        successes: Counter[Hashable] = Counter()
        protected: dict[Hashable, set[Hashable]] = {}
        for row, label, correct in zip(rows, labels, baseline, strict=True):
            key = invoke_scoped(feature, *row)
            counts.setdefault(key, Counter())[label] += 1
            successes[key] += int(correct)
            if correct:
                protected.setdefault(key, set()).add(label)
        corrections = {}
        for key, count in counts.items():
            label, mass = count.most_common(1)[0]
            if mass > successes[key] and (not preserve_successes or
                                         protected.get(key, set()) <= {label}):
                corrections[key] = label
        if corrections:
            proposals.append(Proposal(Corrected(incumbent, feature, corrections, correction_cost)))
    return proposals


def discover(incumbent: Module,
             propose: Callable[[Sequence[tuple[Any, ...]], Sequence[Any]], Sequence[Proposal]],
             rows: Sequence[tuple[Any, ...]], labels: Sequence[Any],
             correct: Callable[[Any, Any], bool], alpha: float = 0.05) -> Discovery:
    """Propose on the first half, test the frozen family on the second.

    Rows supply slot fillings before ordinary inputs, as in Module.invoke.
    Candidates preserve the external contract but may introduce new types and
    decompositions. Tests use alpha/count. Lowest accepted p-value wins, with
    ties in proposal order. Acceptance/ranking use exact rational tails; reported
    float p-values can underflow. Requires independent splits, honest scoring, and
    proposals that cannot inspect or mutate held-out samples. Snapshots are
    shallow; installation and calibration are separate decisions.
    """
    if not math.isfinite(alpha) or not 0 < alpha < 1:
        raise ValueError("alpha must be between zero and one")
    half = len(rows) // 2
    if not half or len(rows) != len(labels):
        raise ValueError("discovery needs at least two labeled rows")
    samples, targets = tuple(rows), tuple(labels)
    contract = incumbent.manifest.contract
    arity = len(contract.slots) + len(contract.inputs)
    if any(len(row) != arity for row in samples):
        raise ValueError("rows must supply slot fillings followed by the incumbent's inputs")
    proposals = tuple(propose(samples[:half], targets[:half]))
    for proposal in proposals:
        if proposal.expert.manifest.contract != incumbent.manifest.contract:
            raise ValueError("proposals must preserve the external contract")
    held = tuple(zip(samples[half:], targets[half:], strict=True))
    baseline = tuple(bool(correct(invoke_scoped(incumbent, *row), label)) for row, label in held)
    trials = []
    probabilities = []
    for proposal in proposals:
        outcomes = tuple(bool(correct(invoke_scoped(proposal.expert, *row), label)) for row, label in held)
        probability = sign_probability(baseline, outcomes)
        probabilities.append(probability)
        trials.append(Trial(proposal, outcomes, float(probability),
                            probability * len(proposals) < alpha))
    accepted_indices = [i for i, trial in enumerate(trials) if trial.accepted]
    chosen = (trials[min(accepted_indices, key=lambda i: probabilities[i])].proposal
              if accepted_indices else None)
    return Discovery(baseline, tuple(trials), chosen)
