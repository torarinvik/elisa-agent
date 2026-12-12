"""Plans that branch on what is seen (THEORY §89.2).

The belief weighs pairs of a world and a state. In each world an action leads from a state to a state, shows an
outcome and pays a reward (``step``). A plan is a tree: an action, then a plan for each outcome that may be seen,
valued by looking ``depth`` steps ahead with ``leaf`` valuing the belief at the horizon, for example by the
``rollout`` of a simple policy, which counts what that policy learns beyond the horizon. A look is an action
that changes no state. A plan that may branch is never worth less than one sequence of actions (89.3). The
worlds, states, actions, outcomes, rewards and the value at the horizon are the caller's.
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import dataclass, field
from math import fsum
from typing import Generic, TypeVar

from nca.runtime import BudgetExceeded

A = TypeVar("A", bound=Hashable)
O = TypeVar("O", bound=Hashable)
Belief = Mapping[tuple[Hashable, Hashable], float]
Step = Callable[[Hashable, Hashable, A], tuple[Hashable, O, float]]


@dataclass(frozen=True)
class Branch(Generic[A, O]):
    """What to do now, what it is worth, and what to do after each outcome it may show."""

    action: A | None
    worth: float
    then: Mapping[O, Branch[A, O]] = field(default_factory=dict)


def outcomes(belief: Belief, action: A, step: Step[A, O]
             ) -> tuple[float, dict[O, tuple[float, dict[tuple[Hashable, Hashable], float]]]]:
    """The reward to expect of an action, and for each outcome its chance and the belief once it is seen."""
    reward, parts = 0.0, dict[O, tuple[float, dict[tuple[Hashable, Hashable], float]]]()
    for (world, state), weight in belief.items():
        if weight <= 0.0:
            continue
        after, seen, paid = step(world, state, action)
        reward += weight * paid
        chance, held = parts.setdefault(seen, (0.0, {}))
        held[(world, after)] = held.get((world, after), 0.0) + weight
        parts[seen] = (chance + weight, held)
    return reward, {seen: (chance, {pair: weight / chance for pair, weight in held.items()})
                    for seen, (chance, held) in parts.items()}


def narrowed(belief: Belief, action: A, seen: O, step: Step[A, O]) -> dict[tuple[Hashable, Hashable], float]:
    """The belief once ``action`` was taken and showed ``seen``: each pair moved on, those that would not have
    shown it dropped; empty where none would."""
    held: dict[tuple[Hashable, Hashable], float] = {}
    for (world, state), weight in belief.items():
        after, shown, _ = step(world, state, action)
        if weight > 0.0 and shown == seen:
            held[(world, after)] = held.get((world, after), 0.0) + weight
    total = fsum(held.values())
    return {pair: weight / total for pair, weight in held.items()} if total > 0.0 else {}


def rollout(belief: Belief, policy: Callable[[Belief], A], step: Step[A, O], steps: int,
            discount: float = 1.0) -> float:
    """What following ``policy`` from a belief is worth over ``steps`` steps (§89.2, 89.8): in each world weighed,
    the policy acts on the belief it would then hold, narrowed by what it sees, so that what it learns on the
    way counts. As the value at a planner's horizon it makes the planner never worse than the policy."""
    total = 0.0
    for (world, state), weight in belief.items():
        if weight <= 0.0:
            continue
        held, here, worth, factor = dict(belief), state, 0.0, 1.0
        for _ in range(steps):
            if not held:
                break
            action = policy(held)
            here, seen, paid = step(world, here, action)
            worth += factor * paid
            factor *= discount
            held = narrowed(held, action, seen, step)
        total += weight * worth
    return total


class Branching(Generic[A, O]):
    """Plans over a belief, each branching on what its actions show. ``budget`` bounds the calls of ``step``;
    ``discount`` weighs what each later step brings, so that of two plans bringing the same the sooner wins."""

    def __init__(self, actions: Sequence[A], step: Step[A, O], leaf: Callable[[Belief], float], *,
                 budget: int = 100_000, discount: float = 1.0) -> None:
        if not actions or budget < 1 or not 0.0 < discount <= 1.0:
            raise ValueError("planning needs actions, a positive budget and a discount in (0, 1]")
        self.actions, self.step, self.leaf, self.budget = tuple(actions), step, leaf, budget
        self.discount = discount
        self.calls = 0
        self._known: dict[tuple[frozenset, int], Branch[A, O]] = {}

    def plan(self, belief: Belief, depth: int) -> Branch[A, O]:
        """The best plan looking ``depth`` steps ahead."""
        if depth < 0:
            raise ValueError("a plan looks ahead by a number of steps")
        key = (frozenset(belief.items()), depth)
        if key in self._known:
            return self._known[key]
        if depth == 0:
            chosen: Branch[A, O] = Branch(None, self.leaf(belief))
        else:
            chosen = Branch(None, float("-inf"))
            for action in self.actions:
                self.calls += sum(1 for weight in belief.values() if weight > 0.0)
                if self.calls > self.budget:
                    raise BudgetExceeded("step-call budget exhausted")
                reward, parts = outcomes(belief, action, self.step)
                then = {seen: self.plan(after, depth - 1) for seen, (_, after) in parts.items()}
                worth = reward + self.discount * fsum(chance * then[seen].worth for seen, (chance, _) in parts.items())
                if worth > chosen.worth:
                    chosen = Branch(action, worth, then)
        self._known[key] = chosen
        return chosen
