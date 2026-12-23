"""Ways to a goal, of the kernel against the same searches written in Python (THEORY §89.4)."""

from __future__ import annotations

from collections.abc import Callable
from random import Random
from typing import Any

import pytest
import ways_reference as reference

from nca.planner.dynamics import PlanFollower, plan_actions
from nca.planner.waypoints import Waypoints, plan_through
from nca.runtime import BudgetExceeded, UnresolvedRequest


class Predicted:
    """A random graph of states, each a list that holds its key; some predictions are unknown."""

    def __init__(self, random: Random) -> None:
        self.states, self.actions = random.randint(2, 40), tuple(range(random.randint(1, 4)))
        self.edges = {(state, action): random.randrange(self.states) if random.random() < .85 else None
                      for state in range(self.states) for action in self.actions}
        self.asked: list[tuple[int, int]] = []

    def predict(self, state: list[int], action: int) -> list[int]:
        self.asked.append((state[0], action))
        after = self.edges[state[0], action]
        if after is None:
            raise UnresolvedRequest("unknown")
        return [after]


def outcome(function: Callable[[], object], world: Predicted) -> tuple[object, list[tuple[int, int]]]:
    """What a search answers or refuses with, and what it asked."""
    world.asked = []
    try:
        found: Any = function()
    except (BudgetExceeded, UnresolvedRequest) as refusal:
        found = type(refusal), str(refusal)
    return found, world.asked


@pytest.mark.parametrize("seed", range(80))
def test_searches_match_the_reference_call_for_call(seed: int) -> None:
    random = Random(seed)
    world = Predicted(random)
    for _ in range(6):
        initial, goal = [random.randrange(world.states)], random.randrange(world.states + 2)

        def arrives(state: list[int], goal: int = goal) -> bool:
            return state[0] == goal

        limits = {"key": lambda state: ("key", state[0]), "max_calls": random.choice((3, 30, 10_000)),
                  "max_states": random.choice((3, 1000))}
        ours, theirs = (outcome(lambda: search(initial, arrives, world.actions, world.predict, **limits), world)
                        for search in (plan_actions, reference.plan_actions))
        assert ours == theirs
        waypoints = {("key", state): random.choice((0., 1., 5.)) for state in random.sample(
            range(world.states), random.randint(0, world.states // 2))}
        given = (initial, arrives, world.actions, world.predict, limits["key"], waypoints)
        bounds = {"reach": random.randint(1, 4), "max_calls": limits["max_calls"]}
        ours, theirs = (outcome(lambda: search(*given, **bounds), world)
                        for search in (plan_through, reference.plan_through))
        assert ours == theirs


@pytest.mark.parametrize("seed", range(40))
def test_a_followed_way_matches_the_reference(seed: int) -> None:
    random = Random(500 + seed)
    world = Predicted(random)
    goal = random.randrange(world.states)
    bounds = {"key": lambda state: state[0], "max_calls": random.choice((8, 1000)), "max_states": random.choice((4, 1000))}
    ours, theirs = (kind(lambda state: state[0] == goal, world.actions, world.predict, **bounds)
                    for kind in (PlanFollower, reference.PlanFollower))
    state = [random.randrange(world.states)]
    for _ in range(40):
        chance = random.random()
        if chance < .1:
            ours.invalidate()
            theirs.invalidate()
        elif chance < .3:
            assert ours.match(state) == theirs.match(state)
        one, other = outcome(lambda: ours.propose(state), world), outcome(lambda: theirs.propose(state), world)
        assert one == other
        step = one[0]
        moves = hasattr(step, "action") and random.random() < .8
        state = [world.edges[state[0], step.action]] if moves else [random.randrange(world.states)]


@pytest.mark.parametrize("seed", range(20))
def test_waypoints_are_counted_as_in_the_reference(seed: int) -> None:
    random = Random(900 + seed)
    ours, theirs = Waypoints(), reference.Waypoints()
    for _ in range(30):
        way = [("state", random.randrange(9)) for _ in range(random.randint(0, 12))]
        ours.learn(way)
        theirs.learn(way)
        for share in (0., .3, .6):
            assert ours.most(share) == theirs.most(share)
    assert ours.ways == theirs.ways == 30


def test_errors_of_the_caller_pass() -> None:
    def broken(state: int, action: int) -> int:
        raise LookupError("no model")

    with pytest.raises(LookupError, match="no model"):
        plan_actions(0, lambda state: state == 3, (1,), broken, key=int, max_calls=5, max_states=5)
    with pytest.raises(ZeroDivisionError):
        plan_through(0, lambda state: 1 // state == 3, (1,), int.__add__, int, {}, reach=2, max_calls=5)
    with pytest.raises(TypeError):
        plan_actions(0, lambda state: state == 3, (1,), int.__add__, key=lambda state: [state], max_calls=5, max_states=5)
