"""The kernel's functions for competing explanations and for votes in plain Python, for comparison
with it.

Explanations stand at places, the open one first.
"""
from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from nca.evidence.redundancy import upper_float


class ExplanationError(RuntimeError):
    """What the kernel raises where no explanation allows an observation."""


@dataclass
class _Weighed:
    share: float
    room: int
    logs: list[float]
    numbers: list[int]
    best: int
    next: int
    revisions: list[int]
    observed: int = 0
    surprise: float = 0.0


def open_explanations(named: Sequence[float], share: float, room: int) -> _Weighed:
    logs = [math.log(weight) if weight > 0.0 else -math.inf for weight in (1.0 - math.fsum(named), *named)]
    return _Weighed(share, room, logs, list(range(len(logs))), _greatest(logs), len(logs), [])


def open_even_explanations(named: int, open: float, share: float, room: int) -> _Weighed:
    kept = open_explanations([(1.0 - open) / named] * named if named else [], share, room)
    kept.logs[0] = math.log(open) if named else 0.0
    return kept


def _greatest(logs: Sequence[float]) -> int:
    return max(range(len(logs)), key=logs.__getitem__)


def explanation_weights(kept: _Weighed) -> list[float]:
    return [math.exp(value) for value in kept.logs]


def explanation_logs(kept: _Weighed) -> list[float]:
    return kept.logs.copy()


def explanation_numbers(kept: _Weighed) -> list[int]:
    return kept.numbers.copy()


def explanations_observed(kept: _Weighed) -> int:
    return kept.observed


def explanations_surprise(kept: _Weighed) -> float:
    return kept.surprise


def explanation_revisions(kept: _Weighed) -> list[int]:
    return kept.revisions.copy()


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


def explanations_observe(kept: _Weighed, likely: Sequence[float]) -> float:
    joint = [value + said for value, said in zip(kept.logs, likely, strict=True)]
    whole = _log_sum(joint)
    if not math.isfinite(whole):
        raise ExplanationError("no explanation allows this observation")
    kept.logs = [value - whole for value in joint]
    before, kept.best = kept.best, _greatest(kept.logs)
    kept.observed, kept.surprise = kept.observed + 1, -whole
    if kept.best != before:
        kept.revisions += [kept.observed, kept.numbers[before], kept.numbers[kept.best]]
    return -whole


def explanations_miss(kept: _Weighed) -> None:
    kept.surprise = 0.0


def explanations_propose(kept: _Weighed, share: float) -> list[int]:
    dropped = -1
    if kept.room and len(kept.logs) > kept.room:
        dropped = kept.numbers[min(range(1, len(kept.logs)), key=kept.logs.__getitem__)]
        explanations_drop(kept, dropped)
    kept.numbers.append(kept.next)
    kept.next += 1
    kept.logs.append(kept.logs[0] + math.log(share))
    kept.logs[0] += math.log1p(-share)
    return [kept.next - 1, dropped]


def explanations_drop(kept: _Weighed, number: int) -> None:
    place = kept.numbers.index(number)
    del kept.numbers[place]
    kept.logs[0] = _log_sum([kept.logs[0], kept.logs.pop(place)])
    kept.best = _greatest(kept.logs) if kept.best == place else kept.best - (kept.best > place)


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
