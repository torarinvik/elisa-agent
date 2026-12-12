"""Looking where it matters (THEORY §89.1).

A belief weighs worlds; each action is worth something in each world. A look shows an outcome with a chance
that depends on the world, and is worth what acting after it adds over acting now, less its price: the value of
information, computed with ``expected_test_gain`` and the worth of the best action as the continuation. A look
is taken only where it pays; one that cannot change the choice is worth nothing (89.2), however uncertain the
belief. The worlds, actions, looks and values are the caller's.
"""

from __future__ import annotations

from collections.abc import Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from math import fsum
from typing import TypeVar

from nca.evidence.experiments import expected_test_gain

A = TypeVar("A", bound=Hashable)


@dataclass(frozen=True)
class Look:
    """A look: for each world, the chance of each outcome it may show, and what it costs."""

    name: Hashable
    chances: Sequence[Sequence[float]]
    price: float = 0.0


def worth(belief: Sequence[float], values: Mapping[A, Sequence[float]], action: A) -> float:
    """What one action is worth under a belief."""
    return fsum(weight * value for weight, value in zip(belief, values[action], strict=True))


def best(belief: Sequence[float], values: Mapping[A, Sequence[float]]) -> A:
    """The action worth most under a belief, the first of those that tie."""
    return max(values, key=lambda action: worth(belief, values, action))


def acting(belief: Sequence[float], values: Mapping[A, Sequence[float]]) -> float:
    """What acting now is worth: the worth of the best action."""
    return max(worth(belief, values, action) for action in values)


def look_worth(belief: Sequence[float], values: Mapping[A, Sequence[float]], look: Look,
               opportunities: int = 1) -> float:
    """What a look adds to acting, over as many choices as it serves, less its price (89.1)."""
    return expected_test_gain(belief, look.chances, lambda posterior: acting(posterior, values), opportunities,
                              look.price)


def where_to_look(belief: Sequence[float], values: Mapping[A, Sequence[float]], looks: Iterable[Look],
                  opportunities: int = 1) -> Look | None:
    """The look that adds most to acting for its price, or nothing where none adds more than it costs."""
    chosen, most = None, 0.0
    for look in looks:
        gain = look_worth(belief, values, look, opportunities)
        if gain > most:
            chosen, most = look, gain
    return chosen


def after(belief: Sequence[float], look: Look, outcome: int) -> tuple[float, ...]:
    """The belief once a look has shown an outcome."""
    joint = [weight * chances[outcome] for weight, chances in zip(belief, look.chances, strict=True)]
    total = fsum(joint)
    if total <= 0.0:
        raise ValueError("the outcome was given no chance in any world believed in")
    return tuple(value / total for value in joint)
