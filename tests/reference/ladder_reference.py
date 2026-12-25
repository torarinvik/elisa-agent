"""Ladders in plain Python and PyTorch, for comparison with the native ones (``nca.ladder``)."""

from __future__ import annotations

from collections.abc import Callable, Sequence
import math
from numbers import Integral
from typing import Any

import numpy as np
import torch
from torch import nn

from nca.abi import Module
from nca.effects import invoke_scoped
from nca.ladder import (Certificate, ClimbPriority, Decision, DecisionKey, Distribution, Floor, MissingCalibrationError,
                        RankedObservation, RankedReading, Reading, Refinement, State, Stop, charge_per_cost, decision_key)
from nca.refinement.policies import _cost_aware_choice

_NO_MASS = "calibrated decision requires finite log weights with positive mass"


class _Unavailable(Exception):
    def __init__(self, index: int) -> None:
        self.index = index


def _layout(key: DecisionKey, width: int) -> tuple[list[int], list[list[int]]]:
    """The classes a decision ranges over, and each entry's positions among them."""
    parts = [[e] if isinstance(e, int) else list(e) for e in (range(width) if key is None else key)]
    union = [c for part in parts for c in part]
    if not parts or not all(parts) or min(union) < 0 or len(set(union)) != len(union):
        raise ValueError("decision groups must form a nonempty partition of nonnegative class indices")
    if max(union) >= width:
        raise IndexError("decision column outside the score matrix")
    ends = np.cumsum([len(part) for part in parts]).tolist()
    return union, [list(range(end - len(part), end)) for part, end in zip(parts, ends)]


def _selected(log: torch.Tensor, union: Sequence[int]) -> torch.Tensor:
    """The log weights of some classes. Whole numbers are shifted by their exact differences."""
    if log.is_floating_point():
        return log[..., list(union)].double()
    rows = log.numpy()[..., list(union)].reshape(-1, len(union)).tolist()
    return torch.tensor([[float(value - max(row)) for value in row] for row in rows],
                        dtype=torch.float64).reshape(*log.shape[:-1], len(union))


def _scores(log: torch.Tensor, temperature: float) -> torch.Tensor:
    maximum = log.amax(dim=-1, keepdim=True)
    if not bool(torch.isfinite(maximum).all()):
        raise ValueError(_NO_MASS)
    difference = log - maximum
    if temperature > 1:  # A finite difference can overflow before a large divisor rescales it.
        return torch.where(torch.isneginf(difference) & torch.isfinite(log),
                           log / temperature - maximum / temperature, difference / temperature)
    return difference / temperature


def _first_largest(weights: torch.Tensor | Sequence[float], union: Sequence[int]) -> int:
    """The place among some classes of the first with the largest weight, compared as they are given."""
    values = weights.tolist() if isinstance(weights, torch.Tensor) else weights
    chosen = [values[c] for c in union]
    if any(not math.isfinite(value) or value < 0 for value in chosen):
        raise ValueError("weights that decide must be finite and nonnegative")
    return max(range(len(chosen)), key=chosen.__getitem__)


def _ranked_top(weights: Sequence[float], classes: Sequence[int] | None) -> int:
    union = range(len(weights)) if classes is None else classes
    return union[_first_largest(weights, union)]


def risk(reading: torch.Tensor, classes: Decision = None) -> float:
    union, positions = _layout(decision_key(classes), len(reading))
    top = _first_largest(reading, union)
    mass = [float(reading[c]) for c in union]
    if max(mass) == 0:
        raise ValueError("decision weights must have positive mass")
    scaled = [value / max(mass) for value in mass]
    outside = [value for part in positions if top not in part for value in (scaled[i] for i in part)]
    value = math.fsum(outside) / math.fsum(scaled)
    return math.nextafter(0.0, 1.0) if value == 0.0 and any(
        mass[i] for part in positions if top not in part for i in part) else value


class Rung:
    """An expert read through temperatures fitted on held-out labeled inputs."""

    def __init__(self, module: Module | None, temperatures: dict[DecisionKey, float] | None = None,
                 held_out: tuple[torch.Tensor, torch.Tensor] | None = None) -> None:
        self.module, self.held_out = module, held_out
        self.temperatures: dict[DecisionKey, float] = temperatures or {}

    @property
    def cost(self) -> float:
        assert self.module is not None
        return self.module.manifest.cost

    def observe(self, value: Any) -> torch.Tensor:
        return torch.from_numpy(np.array(self.observe_ranked(value).logits))

    def observe_ranked(self, value: Any) -> RankedObservation:
        weights = [float(weight) for weight in invoke_scoped(self.module, value)]
        if not any(weights) or any(not math.isfinite(weight) or weight < 0 for weight in weights):
            raise ValueError("expert output must contain finite nonnegative weights with positive mass")
        logs = [math.log(weight or math.nextafter(0.0, 1.0)) for weight in weights]
        return RankedObservation(torch.tensor(logs, dtype=torch.float64), tuple(weights))

    def calibrate(self, values: Sequence[Any], labels: torch.Tensor) -> None:
        observations = torch.stack([self.observe(value) for value in values])
        self.held_out = observations, labels
        self.temperatures = {None: self._fit(observations, labels)}

    def temperature(self, classes: Decision = None) -> float:
        key = decision_key(classes)
        if key in self.temperatures:
            return self.temperatures[key]
        if self.held_out is None or key is None:
            return 1.0
        log, labels = self.held_out
        union, positions = _layout(key, log.shape[1])
        entry = {union[i]: k for k, part in enumerate(positions) for i in part}
        rows = [row for row, label in enumerate(labels.tolist()) if label in entry]
        if not rows:
            if len(positions) == 1:
                return 1.0  # A single entry has no decision ambiguity.
            raise MissingCalibrationError("cannot fit decision temperature without matching held-out labels")
        targets = torch.tensor([entry[int(labels[row])] for row in rows])
        self.temperatures[key] = self._fit(log[rows][:, union], targets, positions)
        return self.temperatures[key]

    def reading(self, log: torch.Tensor | RankedObservation) -> torch.Tensor:
        return self.distribution(log)

    def _log_shares(self, log: torch.Tensor | RankedObservation, classes: Decision) -> torch.Tensor:
        if isinstance(log, RankedObservation):
            log = torch.from_numpy(np.array(log.logits))
        union, positions = _layout(decision_key(classes), log.shape[-1])
        scores = _scores(_selected(log, union), self.temperature(classes))
        normalizer = torch.logsumexp(scores, dim=-1)
        return torch.stack([torch.logsumexp(scores[..., part], dim=-1) - normalizer for part in positions], dim=-1)

    def distribution(self, log: torch.Tensor | RankedObservation, classes: Decision = None) -> torch.Tensor:
        given = torch.from_numpy(np.array(log.logits)) if isinstance(log, RankedObservation) else log
        return self._log_shares(log, classes).exp().to(
            given.dtype if given.is_floating_point() else torch.get_default_dtype())

    def log_distribution(self, log: torch.Tensor | RankedObservation, classes: Decision = None) -> torch.Tensor:
        return self._log_shares(log, classes)

    def risk(self, log: torch.Tensor | RankedObservation, classes: Decision = None, *,
             reading: torch.Tensor | None = None) -> float:
        weights: Any = (log.weights if isinstance(log, RankedObservation) else
                        self.reading(log) if reading is None else reading)
        if isinstance(log, RankedObservation):
            log = torch.from_numpy(np.array(log.logits))
        union, positions = _layout(decision_key(classes), len(log))
        top = _first_largest(weights, union)
        logs = _selected(log, union)
        outside = [i for part in positions if top not in part for i in part]
        if not outside or not bool(torch.isfinite(logs[outside]).any()):
            return 0.0
        scores = _scores(logs, self.temperature(classes))
        value = math.exp(float(torch.logsumexp(scores[outside], dim=0) - torch.logsumexp(scores, dim=0)))
        return value or math.nextafter(0.0, 1.0)

    @staticmethod
    def _fit(log: torch.Tensor, labels: torch.Tensor, entries: Sequence[Sequence[int]] | None = None) -> float:
        """Minimize label negative log-likelihood over a fixed temperature grid.

        Each label names an entry (a group of columns) when ``entries`` is given.
        """
        temperatures = np.geomspace(0.1, 8.0, 120)
        log = log.double()
        shifted = _scores(log, 1.0)
        overflowed = bool((torch.isneginf(shifted) & torch.isfinite(log)).any())

        def nll(t: float) -> float:
            scores = _scores(log, t) if overflowed and t > 1 else shifted / t
            scaled = torch.log_softmax(scores, dim=-1)
            if entries is not None:
                scaled = torch.stack([scaled[:, list(e)].logsumexp(dim=-1) for e in entries],
                                     dim=-1)
            loss = nn.functional.nll_loss(scaled, labels).item()
            if math.isfinite(loss):
                return loss
            # Compute the average without first forming an overflowing row loss
            # or sum. Normalize each target group relative to its own maximum.
            if entries is not None:
                target_max = torch.empty_like(log[:, 0])
                target_norm = torch.empty_like(scores[:, 0])
                for index, entry in enumerate(entries):
                    selected_rows = labels == index
                    if bool(selected_rows.any()):
                        target_log = log[selected_rows][:, list(entry)]
                        selected_max = target_log.amax(dim=-1)
                        if not bool(torch.isfinite(selected_max).all()):
                            return math.inf
                        target_max[selected_rows] = selected_max
                        target_norm[selected_rows] = torch.logsumexp(
                            _scores(target_log, t), dim=-1)
            else:
                target_max = log.gather(1, labels[:, None]).squeeze(1)
                if not bool(torch.isfinite(target_max).all()):
                    return math.inf
                target_norm = torch.zeros_like(target_max)
            maxima = log.amax(dim=-1)
            count = labels.numel()
            pairs = torch.stack((maxima, target_max), dim=-1)
            gap = -_scores(pairs, t * count)[:, 1]
            normalizer = torch.logsumexp(scores, dim=-1)
            return (gap + (normalizer - target_norm) / count).sum().item()

        return float(min(temperatures, key=nll))


def _upper_sum(values: Sequence[float]) -> float:
    """Bound the exact sum of nonnegative binary64 inputs from above."""
    total = 0.0
    for x in values:
        rounded = total + float(x)
        if math.isinf(rounded):
            return rounded
        part = rounded - total
        residual = (total - (rounded - part)) + (float(x) - part)
        total = math.nextafter(rounded, math.inf) if residual > 0.0 else rounded
    return total


def _lower_values(values: Sequence[float]) -> list[float]:
    rounded_values = []
    for value in values:
        rounded = float(value)
        rounded_values.append(math.nextafter(rounded, 0.0) if rounded > value else rounded)
    return rounded_values


def _lower_sum(values: Sequence[float]) -> float:
    """Bound the exact sum of nonnegative inputs from below."""
    rounded_values = _lower_values(values)
    total = 0.0
    for x in rounded_values:
        rounded = total + x
        if math.isinf(rounded):
            total = math.nextafter(rounded, 0.0)
            continue
        part = rounded - total
        residual = (total - (rounded - part)) + (x - part)
        total = math.nextafter(rounded, 0.0) if residual < 0.0 else rounded
    return total


def allocate_risk(bound: float, priorities: Sequence[float]) -> list[float]:
    if not math.isfinite(bound) or bound < 0:
        raise ValueError("bound must be finite and nonnegative")
    if len(priorities) == 0:
        raise ValueError("risk allocation requires at least one item")
    if any(not math.isfinite(p) or p < 0 for p in priorities):
        raise ValueError("priorities must be finite and nonnegative")
    scale = max(priorities)
    weights = [p / scale for p in priorities] if scale > 0 else [1.0] * len(priorities)
    total = math.fsum(weights)
    shares = [bound * (w / total) for w in weights]
    if bound > 0 and not any(shares):
        shares[max(range(len(priorities)), key=priorities.__getitem__)] = bound
    if bound > 0:
        top = max(range(len(shares)), key=shares.__getitem__)
        total, correction = 0.0, 0.0
        for share in shares:
            if share > 0:
                updated = total + share
                if updated == math.inf:
                    return shares
                virtual = updated - total
                residual = (total - (updated - virtual)) + (share - virtual)
                if residual:
                    correction = math.nextafter(correction + residual, -math.inf)
                total = updated
        estimate = total + correction
        lower = math.nextafter(estimate, 0.0) if estimate > 0 else 0.0
        if shares[top] < bound and lower < bound:
            deficit = math.nextafter(bound - lower, math.inf)
            increased = shares[top] + deficit
            shares[top] = bound if increased >= bound else math.nextafter(increased, math.inf)
    return shares


def refine(values: Sequence[Any], ladders: Sequence[Sequence[Rung]], delta: float,
           start: int = 0, classes: Sequence[Decision] | None = None,
           certificate: Certificate | None = None, floor: Floor | None = None,
           additive_floor: bool = False, stop: Stop | None = None,
           trace: list[State] | None = None,
           observe: Callable[[Refinement], None] | None = None, *,
           priority: ClimbPriority | None = None, ranked: bool = False) -> Refinement:
    if math.isnan(delta) or delta < 0:
        raise ValueError("target must be nonnegative and not NaN")
    decisions = list(classes) if classes is not None else [None] * len(values)
    if len(decisions) != len(values):
        raise ValueError("classes must contain exactly one decision per value")
    if len(ladders) != len(values) or any(not ladder for ladder in ladders):
        raise ValueError("ladders must contain one nonempty ladder per value")
    levels = [0] * len(values)
    observations: list[Any] = [None] * len(values)
    readings: list[Reading] = [torch.empty(0)] * len(values)
    found: dict[tuple[str, int, DecisionKey], Any] = {}
    cost = 0.0

    def climb(i: int) -> None:
        nonlocal cost
        rung = ladders[i][levels[i]]
        for known in [known for known in found if known[1] == i]:
            del found[known]
        observations[i] = rung.observe_ranked(values[i]) if ranked else rung.observe(values[i])
        numeric = rung.reading(observations[i])
        readings[i] = RankedReading(tuple(numeric.tolist()), observations[i].weights) if ranked else numeric
        cost += rung.cost

    def asked(kind: str, i: int, decision: Decision) -> Any:
        """What an item's present rung makes of a decision, worked out once for each reading."""
        key = decision_key(decision)
        if (kind, i, key) not in found:
            options = {"reading": None if ranked else readings[i]} if kind == "risk" else {}
            try:
                found[kind, i, key] = getattr(ladders[i][levels[i]], kind)(observations[i], decision, **options)
            except MissingCalibrationError:
                found[kind, i, key] = None
        if found[kind, i, key] is None:
            raise _Unavailable(i)
        return found[kind, i, key]

    def item_risk(i: int, decision: Decision) -> float:
        value: float = asked("risk", i, decision)
        return value

    current = Distribution(lambda i, decision: asked("distribution", i, decision), levels.__getitem__,
                           log_lookup=lambda i, decision: asked("log_distribution", i, decision))

    for i in range(len(values)):
        climb(i)
        while levels[i] < min(start, len(ladders[i]) - 1):
            levels[i] += 1
            climb(i)
    while True:
        unavailable: set[int] = set()
        try:
            if certificate is not None:
                account = certificate(readings, item_risk, current)
            else:
                account = {i: item_risk(i, d) for i, d in enumerate(decisions)}
        except _Unavailable as exc:
            unavailable.add(exc.index)
            account = None
        if account is None:
            charges = {}
            for i, decision in enumerate(decisions):
                try:
                    charges[i] = item_risk(i, decision)
                except _Unavailable:
                    unavailable.add(i)
                    charges[i] = 1.0
            for i in unavailable:
                charges[i] = 1.0
        else:
            charges = account
        binary_charges = []
        for i, charge in charges.items():
            if (isinstance(i, bool) or (not isinstance(i, int) and not isinstance(i, Integral))
                    or not 0 <= i < len(values) or not math.isfinite(charge) or charge < 0):
                raise ValueError("certificate charges must have valid item indices and finite nonnegative values")
            rounded = float(charge)
            if charge > rounded:
                rounded = math.nextafter(rounded, math.inf)
            binary_charges.append(rounded)
        bound = math.inf if account is None else _upper_sum(binary_charges)
        if account is not None and not math.isfinite(bound):
            raise ValueError("certificate charges must have a finite total")
        available = account is not None
        if observe is not None:
            observe(Refinement(list(readings), cost, bound,
                               not available or bound > delta, available))
        if available and bound <= delta:
            break
        if not unavailable and (floor is not None or (certificate is None and additive_floor)):
            fixed = frozenset(i for i in range(len(values)) if levels[i] + 1 >= len(ladders[i]))
            if floor is not None:
                try:
                    if floor(readings, item_risk, fixed) > delta:
                        break
                except _Unavailable:
                    pass  # An unavailable floor cannot justify early abstention.
            elif _lower_sum([charges[i] for i in fixed]) > delta:
                break
        open_ = [i for i in charges if levels[i] + 1 < len(ladders[i])]
        if not open_:
            break
        if trace is not None or stop is not None:
            state = State(bound, sum(charges[i] for i in open_), cost)
            if trace is not None:
                trace.append(state)
            if stop is not None and stop(state):
                break
        if priority is None:
            i = max(open_, key=charges.__getitem__)
        elif priority is charge_per_cost:
            i = _cost_aware_choice(open_, charges, ladders, levels)
        else:
            def score(i: int) -> float:
                value = priority(i, float(charges[i]), float(ladders[i][levels[i] + 1].cost))
                if math.isnan(value):
                    raise ValueError("climb priority must not be NaN")
                return value
            i = max(open_, key=score)
        levels[i] += 1
        climb(i)
    return Refinement(readings, cost, bound, not available or bound > delta, available)
