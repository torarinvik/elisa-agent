"""Looking where it matters and how far ahead, written in Python: what the tests compare the kernels with (THEORY §89)."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from math import fsum, inf
from typing import TypeVar

from nca.evidence.experiments import expected_test_gain
from nca.planner.looking import Look

A = TypeVar("A", bound=Hashable)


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


class Horizon:
    """The depth to look to in each context. ``cost`` gives what looking to a depth costs, in the units of the
    values; the deepest is looked to in a context for its first ``settle`` choices and every ``check``-th after,
    to keep the losses learned."""

    def __init__(self, depths: Sequence[int], cost: Callable[[int], float], *, rate: float = 0.1,
                 settle: int = 5, check: int = 10) -> None:
        if not depths or not 0.0 < rate <= 1.0 or settle < 1 or check < 1:
            raise ValueError("depths, a rate in (0, 1], and positive settling and checking counts are needed")
        self.depths, self.cost, self.rate, self.settle, self.check = sorted(depths), cost, rate, settle, check
        self.loss: dict[tuple[Hashable, int], float] = {}
        self.made: dict[Hashable, int] = {}

    @property
    def deepest(self) -> int:
        return self.depths[-1]

    def depth(self, context: Hashable) -> int:
        """The depth to look to now in this context."""
        made = self.made.get(context, 0)
        self.made[context] = made + 1
        if made < self.settle or made % self.check == 0:
            return self.deepest
        return min(self.depths, key=lambda depth: self.loss.get((context, depth), inf) + self.cost(depth))

    def judged(self, context: Hashable, losses: Mapping[int, float]) -> None:
        """Take in what each depth would have lost, from a deepest look in this context."""
        for depth, lost in losses.items():
            held = self.loss.get((context, depth))
            self.loss[(context, depth)] = lost if held is None else held + self.rate * (lost - held)
