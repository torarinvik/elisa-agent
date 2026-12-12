"""How far to look ahead, by context (THEORY §89.5).

Looking deeper costs search; acting on a shallower look may choose worse. Each time the deepest look is made in
a context, the choice each shallower depth would have made is valued by the deepest look, and the loss is kept
as a running mean for that depth in that context (``hindsight``). Otherwise the depth whose loss and cost
together are least is looked to: nought, a reflex, where nothing deeper has helped there. The objective is not
touched: the caller values every depth by the same measure. Contexts, depths and costs are the caller's.
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Mapping, Sequence
from math import inf

A = Hashable


def hindsight(choices: Mapping[int, A], deepest: Mapping[A, float]) -> dict[int, float]:
    """For each depth, how much less its choice is worth than the best, both valued by the deepest look."""
    top = max(deepest.values())
    return {depth: top - deepest[action] for depth, action in choices.items()}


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
