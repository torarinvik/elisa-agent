"""The Python reference of native choices among hypotheses and learners, with the kernel's functions."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Sequence
from math import sqrt


def budget_shares(goals: Sequence[int], budget: int) -> list[int]:
    total = sum(sqrt(count) for count in goals)
    return [max(1, int(budget * sqrt(count) / total)) for count in goals]


def behaviour_classes(width: int) -> dict[tuple[int, ...], None]:
    """The classes met; every behaviour answers on ``width`` inputs."""
    return {}


def add_behaviour(classes: dict[tuple[int, ...], None], behaviour: Sequence[int]) -> bool:
    before = len(classes)
    classes.setdefault(tuple(behaviour))
    return len(classes) > before


def behaviour_of(classes: dict[tuple[int, ...], None], number: int) -> tuple[int, ...]:
    return list(classes)[number]


def narrow_hypotheses(hypotheses: int, cases: int, ask: Callable[[int, int], int]) -> tuple[int, int, int]:
    remaining = list(range(hypotheses))
    labels = evaluations = 0
    for case in range(cases):
        if len(remaining) <= 1 and labels:
            break
        answer = ask(-1, case)
        labels += 1
        evaluations += len(remaining)
        remaining = [hypothesis for hypothesis in remaining if ask(hypothesis, case) == answer]
    return remaining[0] if remaining else -1, labels, evaluations


def rank_learners(learners: int, cases: int, every: int, scores: array[int], ask: Callable[[int, int], int]) -> list[int]:
    for learner in range(learners):
        scores[learner] = -1 if not ask(learner, -1) else sum(ask(learner, case) for case in range(0, cases, every))
    return sorted((learner for learner in range(learners) if scores[learner] > 0), key=lambda learner: -scores[learner])
