"""Plans that branch on what is seen, of the kernel against the same written in Python (THEORY §89.2)."""

from __future__ import annotations

from collections.abc import Hashable
from random import Random
from typing import Any

import branching_reference as reference
import pytest

from nca.planner.branching import Belief, Branch, Branching, narrowed, outcomes, rollout
from nca.runtime import BudgetExceeded


class Worlds:
    """Random worlds with a few states each, in which some actions show the same everywhere and some do not."""

    def __init__(self, random: Random) -> None:
        self.worlds, self.states = random.randint(1, 4), random.randint(1, 4)
        self.actions = ["look", ("go", 1), 2, None][:random.randint(1, 4)]
        self.rows = {(world, state, action): (random.randrange(self.states), random.choice(("dark", ("light", 1), 7)),
                                              random.choice((0., 1., random.uniform(-1., 1.))))
                     for world in range(self.worlds) for state in range(self.states) for action in self.actions}
        self.calls = 0

    def step(self, world: Hashable, state: Hashable, action: Any) -> tuple[Hashable, Hashable, float]:
        self.calls += 1
        return self.rows[world, state, action]

    def belief(self, random: Random) -> dict[tuple[int, int], float]:
        pairs = [(world, state) for world in range(self.worlds) for state in range(self.states)]
        chosen = random.sample(pairs, random.randint(1, len(pairs)))
        weights = [random.choice((0., 1., random.random())) for _ in chosen]
        total = sum(weights) or 1.
        return {pair: weight / total for pair, weight in zip(chosen, weights, strict=True)}


def leaf(belief: Belief) -> float:
    return sum(weight * weight * (1 + state) for (_, state), weight in belief.items())


def same(ours: Branch, theirs: Branch) -> bool:
    return (ours.action == theirs.action and ours.worth == theirs.worth and list(ours.then) == list(theirs.then)
            and all(same(plan, theirs.then[seen]) for seen, plan in ours.then.items()))


@pytest.mark.parametrize("seed", range(60))
def test_plans_match_the_reference(seed: int) -> None:
    random = Random(seed)
    worlds = Worlds(random)
    settings = {"discount": random.choice((1., .9)), "budget": 10_000}
    ours, theirs = (kind(worlds.actions, worlds.step, leaf, **settings) for kind in (Branching, reference.Branching))
    for _ in range(4):
        belief, depth = worlds.belief(random), random.randint(0, 3)
        assert same(ours.plan(belief, depth), theirs.plan(belief, depth))
        assert ours.calls == theirs.calls


@pytest.mark.parametrize("seed", range(60))
def test_policies_and_narrowed_beliefs_match_the_reference(seed: int) -> None:
    random = Random(1000 + seed)
    worlds = Worlds(random)
    belief = worlds.belief(random)

    def policy(held: Belief) -> Any:
        return worlds.actions[int(100 * leaf(held)) % len(worlds.actions)]

    for steps in (0, 1, 4):
        assert rollout(belief, policy, worlds.step, steps, .9) == reference.rollout(belief, policy, worlds.step, steps, .9)
    for action in worlds.actions:
        assert outcomes(belief, action, worlds.step) == reference.outcomes(belief, action, worlds.step)
        for seen in ("dark", 7, "never"):
            assert narrowed(belief, action, seen, worlds.step) == reference.narrowed(belief, action, seen, worlds.step)


def test_a_step_is_asked_once_for_each_pair_and_action_and_equal_plans_are_one() -> None:
    worlds = Worlds(Random(8))
    planner = Branching(worlds.actions, worlds.step, leaf)
    belief = {(world, state): 1. / worlds.worlds / worlds.states
              for world in range(worlds.worlds) for state in range(worlds.states)}
    planner.plan(belief, 5)
    asked = worlds.calls
    assert asked <= len(worlds.rows)
    planner.plan(dict(reversed(belief.items())), 5)
    assert worlds.calls == asked


def test_a_spent_budget_and_errors_of_the_caller_leave_the_planner_usable() -> None:
    fails = True

    def step(world: Hashable, state: Any, action: int) -> tuple[Hashable, Hashable, float]:
        if fails and state == 2:
            raise LookupError("no such state")
        return state + action, state, 1.

    planner = Branching((0, 1), step, lambda belief: 0., budget=15)
    with pytest.raises(LookupError, match="no such state"):
        planner.plan({("one", 1): 1.}, 3)
    fails = False
    assert planner.plan({("one", 1): 1.}, 2).worth == 2.
    with pytest.raises(BudgetExceeded):
        planner.plan({("one", 5): 1.}, 6)
    assert planner.plan({("one", 1): 1.}, 2).worth == 2.
    with pytest.raises(ValueError, match="a state, an outcome and a reward"):
        Branching((0,), lambda world, state, action: (state, 0), leaf).plan({(0, 0): 1.}, 1)
    with pytest.raises(ValueError, match="pairs of a world and a state"):
        Branching((0,), step, leaf).plan({(0,): 1.}, 1)
