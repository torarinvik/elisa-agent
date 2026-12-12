"""What others want, from what they do (THEORY §92)."""

from __future__ import annotations

from collections.abc import Mapping

import pytest

from nca.planner.wanting import MaximumEntropy, Watching

MOVES = ("stay", "left", "right")
STEP = {"stay": 0, "left": -1, "right": 1}


def line(place: int, move: str) -> Mapping[int, float]:
    return {min(max(place + STEP[move], 0), 4): 1.0}


def reached(goal: int, place: int) -> float:
    return 1.0 if place == goal else 0.0


def test_moves_toward_a_goal_raise_its_weight_more_with_each() -> None:
    """With two steps to go from the middle, a move right rules out reaching the left end; with more, every
    move can still reach either end, and says nothing (92.1)."""
    watching = Watching({0: 1.0, 4: 1.0}, MOVES, line, reached, sureness=3.0)
    watching.seen(2, "right", 4)
    assert watching.weights()[4] == pytest.approx(0.5)
    watching.seen(2, "right", 2)
    once = watching.weights()[4]
    watching.seen(3, "right", 1)
    assert 0.5 < once < watching.weights()[4]
    expected = watching.expected(3, 1)
    assert max(expected, key=expected.__getitem__) == "right"
    watching.afresh()
    assert watching.weights() == pytest.approx({0: 0.5, 4: 0.5})


def test_where_sooner_is_better_a_move_says_something_even_with_steps_to_spare() -> None:
    watching = Watching({0: 1.0, 4: 1.0}, MOVES, line, reached, sureness=3.0, along=True)
    watching.seen(2, "right", 4)
    assert watching.weights()[4] > 0.9


def test_a_watcher_sure_of_nothing_learns_nothing_and_a_constant_says_nothing() -> None:
    blind = Watching({0: 1.0, 4: 3.0}, MOVES, line, reached, sureness=0.0)
    blind.seen(2, "right", 4)
    assert blind.weights() == pytest.approx({0: 0.25, 4: 0.75})
    plain = Watching({0: 1.0, 4: 1.0}, MOVES, line, reached, sureness=2.0)
    shifted = Watching({0: 1.0, 4: 1.0}, MOVES, line, lambda goal, place: reached(goal, place) + 0.3, sureness=2.0)
    for watcher in (plain, shifted):
        watcher.seen(2, "left", 2)
        watcher.seen(1, "stay", 1)
    assert plain.weights()[0] > 0.5 and plain.weights() == pytest.approx(shifted.weights())


def test_maximum_entropy_weights_what_the_paths_end_in_and_expects_what_was_seen() -> None:
    def one_hot(place: int) -> list[float]:
        return [1.0 if place == index else 0.0 for index in range(5)]

    learner = MaximumEntropy(MOVES, line, one_hot, spread=3.0)
    paths = [((2, 3, 4, 4), ("right", "right", "stay"))] * 3
    weights = learner.fit(paths, rate=0.2, rounds=300)
    assert max(range(5), key=weights.__getitem__) == 4
    assert learner.likelihood(weights, paths) > learner.likelihood([0.0] * 5, paths)
    assert max(abs(step) for step in learner.gradient(weights, paths)) < 0.05


def test_action_independent_luck_carries_no_preference_information() -> None:
    learner = MaximumEntropy(("a", "b"), lambda *_: {0: 0.5, 1: 0.5}, lambda state: [float(state)])
    assert learner.gradient([0.0], [([0, 1], ["a"])]) == [0.0]


def test_stochastic_policy_gradient_matches_penalized_likelihood() -> None:
    def transition(state: int, action: int) -> dict[int, float]:
        probability = 0.75 if state == action else 0.125
        return {0: probability, 1: 1 - probability}

    learner = MaximumEntropy((0, 1), transition, lambda state: [1.0 - state, float(state)], spread=2.0)
    paths = [([0, 1, 0, 1], [0, 1, 1]), ([1, 0], [0])]
    weights = [0.8, -0.3]

    def objective(index: int, delta: float) -> float:
        trial = weights.copy()
        trial[index] += delta
        return learner.likelihood(trial, paths) - sum(value ** 2 for value in trial) / 8

    step = 1e-5
    slopes = [(objective(i, step) - objective(i, -step)) / (2 * step) for i in range(2)]
    assert learner.gradient(weights, paths) == pytest.approx(slopes, abs=1e-8)


def test_rare_moves_retain_log_likelihood() -> None:
    watching = Watching({0: 1.0, 4: 1.0}, MOVES, line, reached, sureness=1000.0)
    with pytest.raises(ValueError):
        watching.afresh({0: 0.0, 4: 0.0})
    watching.seen(1, "right", 1)
    watching.seen(3, "left", 1)
    assert watching.weights() == pytest.approx({0: 0.5, 4: 0.5})
    learner = MaximumEntropy(MOVES, line, lambda state: [float(state)])
    assert learner.likelihood([1000.0], [([2, 1], ["left"])]) == pytest.approx(-2000.0)
