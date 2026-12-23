"""The kernel's functions for competing explanations and for votes in Python alone, for ``NCA_NATIVE=0`` and for
comparison with it.

Explanations stand at places, the open one first.
"""
from __future__ import annotations

import math
import sys
from collections.abc import MutableSequence, Sequence
from dataclasses import dataclass
from fractions import Fraction
from types import ModuleType

from nca import native


def kernel() -> ModuleType:
    """The compiled functions, or these where there is no kernel."""
    return native.load("stats") or sys.modules[__name__]


class ExplanationError(RuntimeError):
    """What the kernel raises where no explanation allows an observation."""


@dataclass
class _Weighed:
    share: float
    logs: list[float]
    best: int


def open_explanations(share: float, logs: Sequence[float]) -> _Weighed:
    return _Weighed(share, list(logs), _greatest(logs))


def _greatest(logs: Sequence[float]) -> int:
    return max(range(len(logs)), key=logs.__getitem__)


def explanation_weights(kept: _Weighed) -> list[float]:
    return [math.exp(value) for value in kept.logs]


def explanation_logs(kept: _Weighed) -> list[float]:
    return kept.logs.copy()


def explanation_best(kept: _Weighed) -> int:
    return _greatest(kept.logs)


def explanations_spread(kept: _Weighed) -> None:
    others = len(kept.logs) - 1
    if kept.share > 0.0 and others:
        spread = [(1.0 - kept.share) * weight + kept.share * (1.0 - weight) / others
                  for weight in explanation_weights(kept)]
        kept.logs = [math.log(weight) if weight > 0.0 else -math.inf for weight in spread]


def _log_sum(values: Sequence[float]) -> float:
    top = max(values)
    return top + math.log(math.fsum(math.exp(value - top) for value in values)) if math.isfinite(top) else top


def explanations_observe(kept: _Weighed, likely: Sequence[float], places: MutableSequence[int]) -> float:
    joint = [value + said for value, said in zip(kept.logs, likely, strict=True)]
    whole = _log_sum(joint)
    if not math.isfinite(whole):
        raise ExplanationError("no explanation allows this observation")
    kept.logs = [value - whole for value in joint]
    places[0], kept.best = kept.best, _greatest(kept.logs)
    places[1] = kept.best
    return -whole


def explanations_propose(kept: _Weighed, share: float) -> None:
    kept.logs.append(kept.logs[0] + math.log(share))
    kept.logs[0] += math.log1p(-share)


def explanations_lightest(kept: _Weighed) -> int:
    return min(range(1, len(kept.logs)), key=kept.logs.__getitem__, default=-1)


def explanations_drop(kept: _Weighed, place: int) -> None:
    kept.logs[0] = _log_sum([kept.logs[0], kept.logs.pop(place)])
    kept.best = _greatest(kept.logs) if kept.best == place else kept.best - (kept.best > place)


def upper_float(bound: Fraction) -> float:
    """The least double that is not below a rational."""
    value = float(bound)
    return math.nextafter(value, math.inf) if Fraction(value) < bound else value


def vote_risk_independent(risks: Sequence[float]) -> float:
    failing = (len(risks) + 1) // 2
    if failing == 0:
        return 1.0
    sums = [Fraction(1)] + [Fraction(0)] * failing
    for risk in map(Fraction, risks):
        for size in range(failing, 0, -1):
            sums[size] += sums[size - 1] * risk
    return upper_float(min(Fraction(1), sums[failing]))


def vote_risk_dependent(risks: Sequence[float]) -> float:
    values = sorted(map(Fraction, risks), reverse=True)
    failing = (len(values) + 1) // 2
    if failing == 0:
        return 1.0
    remaining, bound = sum(values, Fraction(0)), Fraction(1)
    for omitted in range(failing):
        bound = min(bound, remaining / (failing - omitted))
        remaining -= values[omitted]
    return upper_float(bound)
