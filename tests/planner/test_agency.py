"""Meaningful choice for several entities (THEORY §90)."""

from __future__ import annotations

from collections.abc import Mapping
from math import log
from random import Random

import pytest

from nca import native
from nca.planner.agency import (
    Choice, ChoiceModel, Model, floored, least_price, meaningful_choice, priced, reachable, shortfall,
)

MOVES = ("left", "stay", "right")
STEP = {"left": -1, "stay": 0, "right": 1}


def line(length: int, *, slip: float = 0.0, swapped: bool = False) -> Model[int, str]:
    """Places 0 to ``length - 1`` in a row; a move fails with chance ``slip``; ``swapped`` believes left is right."""
    def model(place: int, move: str) -> Mapping[int, float]:
        direction = -STEP[move] if swapped else STEP[move]
        after = min(max(place + direction, 0), length - 1)
        return {after: 1.0} if after == place or slip == 0.0 else {after: 1.0 - slip, place: slip}
    return model


def choice_on_line(length: int, goals: Mapping[int, float], **models: Model[int, str]) -> Choice:
    plain = line(length)
    chosen = {"alone": plain, "among": plain, "held": plain} | models
    return meaningful_choice(2, MOVES, goals, lambda goal, place: 1.0 if place == goal else 0.0, 3,
                             default="stay", **chosen)  # type: ignore[arg-type]


def random_model(random: Random, states: int, actions: int) -> Model[int, int]:
    table = {}
    for state in range(states):
        for action in range(actions):
            targets = random.sample(range(states), random.randint(1, 3))
            weights = [random.random() + 0.01 for _ in targets]
            table[(state, action)] = {target: weight / sum(weights) for target, weight in zip(targets, weights, strict=True)}
    return lambda state, action: table[(state, action)]


def test_installed_choice_matches_recursive_reference() -> None:
    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    random = Random(31)
    for _ in range(20):
        alone, among, held = (random_model(random, 6, 4) for _ in range(3))
        goals = {0: 1., 1: .25, 2: 0., 3: 2.}
        values = {(goal, state): random.uniform(-1., 1.) for goal in goals for state in range(6)}

        def value(goal: int, state: int) -> float:
            return values[goal, state]

        model = ChoiceModel(range(6), range(3), goals, value, alone=alone, among=among, held=held, default=3)
        for start, steps in ((0, 1), (5, 2), (1, 6)):
            actual = model.evaluate(start, steps)
            expected = meaningful_choice(start, range(3), goals, value, steps, alone=alone, among=among, held=held,
                                         default=3)
            assert vars(actual) == pytest.approx(vars(expected), abs=1e-12)


def test_choice_installation_rejects_unknown_targets_and_preserves_callback_exceptions() -> None:
    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    calls: list[tuple[int, int]] = []

    def world(state: int, action: int) -> dict[int, float]:
        calls.append((state, action))
        return {state + 1: 1.}

    def fail(state: int, action: int) -> dict[int, float]:
        raise LookupError("transition failed")

    for model, exception, message in [(world, ValueError, "outside the model"),
                                      (fail, LookupError, "transition failed")]:
        with pytest.raises(exception, match=message):
            ChoiceModel([0, 1], [3, 4], {0: 1.}, lambda *_: 1., alone=model, among=world, held=world, default=3)
    assert calls == [(0, 3), (0, 4), (1, 3)]


def test_choice_valuation_visits_every_pair_in_order_even_with_zero_weight() -> None:
    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    calls: list[tuple[str, int]] = []

    def value(goal: str, state: int) -> float:
        calls.append((goal, state))
        return float(state)

    def world(state: int, action: int) -> dict[int, float]:
        return {state: 1.}

    ChoiceModel([2, 0, 2], [0], {"first": 0., "second": 1.}, value,
                alone=world, among=world, held=world, default=0)
    assert calls == [("first", 2), ("second", 2), ("first", 0), ("second", 0)]


def test_installed_choice_keeps_the_first_believed_tie_and_ignores_zero_probability() -> None:
    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")

    def world(_state: int, action: int) -> dict[int, float]:
        return {action: 1., 2: 0.}

    model = ChoiceModel(range(3), (0, 1), {"one": 1.}, lambda _, state: float(state),
                        alone=world, among=world, held=lambda *_: {0: 1.}, default=1)
    result = model.evaluate(0, 5000)
    assert result == Choice(log(2), 1., 1., 0., 0., 1.)


def test_the_parts_are_ordered_in_random_worlds() -> None:
    random = Random(0)
    for _ in range(60):
        alone, among, held = (random_model(random, 6, 3) for _ in range(3))
        values = {goal: [random.random() for _ in range(6)] for goal in range(3)}
        choice = meaningful_choice(0, range(3), {goal: random.random() + 0.1 for goal in values},
                                   lambda goal, state: values[goal][state], random.randint(1, 4), alone=alone,
                                   among=among, held=held, default=0)
        assert choice.best >= choice.reach - 1e-12 >= choice.understood - 2e-12


def test_reaching_believing_and_others_each_take_their_part() -> None:
    goals = {0: 1.0, 4: 1.0}
    plain = choice_on_line(5, goals)
    assert plain.count == pytest.approx(log(5)) and plain.best == plain.reach == plain.free == pytest.approx(1.0)
    slipping = choice_on_line(5, goals, alone=line(5, slip=0.5), among=line(5, slip=0.5))
    assert slipping.best == pytest.approx(1.0) and slipping.reach == pytest.approx(0.5)
    wrong = choice_on_line(5, goals, held=line(5, swapped=True))
    assert wrong.reach == pytest.approx(1.0) and wrong.understood == pytest.approx(0.0)
    blocked = choice_on_line(5, goals, among=lambda place, move: {max(min(place + STEP[move], 2), 0): 1.0})
    assert blocked.understood == pytest.approx(1.0) and blocked.free == pytest.approx(0.5)


def test_a_wrong_belief_can_be_worse_than_not_choosing() -> None:
    graded = meaningful_choice(2, MOVES, {"far right": 1.0}, lambda goal, place: place / 4, 3, alone=line(5),
                               among=line(5), held=line(5, swapped=True), default="stay")
    assert graded.default == pytest.approx(0.5) and graded.free == pytest.approx(0.0)
    assert graded.meaningful < 0.0


def test_a_choice_that_changes_nothing_is_worth_nothing() -> None:
    def same(place: int, move: str) -> Mapping[int, float]:
        return {0: 0.3, 3: 0.7}

    choice = meaningful_choice(2, MOVES, {0: 1.0, 3: 2.0}, lambda goal, place: 1.0 if place == goal else 0.0, 2,
                               alone=same, among=same, held=same, default="stay")
    assert choice.count == pytest.approx(log(2)) and choice.meaningful == pytest.approx(0.0)


def test_outcomes_no_goal_values_add_to_the_count_and_nothing_else() -> None:
    goals = {3: 1.0}
    narrow = choice_on_line(5, goals)

    def with_pits(place: int, move: str) -> Mapping[int, float]:
        return {10 + place: 1.0} if move == "stay" and place < 10 else line(5)(place if place < 10 else place - 10, move)

    wide = meaningful_choice(2, MOVES, goals, lambda goal, place: 1.0 if place == goal else 0.0, 3, alone=with_pits,
                             among=with_pits, held=with_pits, default="right")
    assert len(reachable(2, MOVES, with_pits, 3)) > len(reachable(2, MOVES, line(5), 3))
    assert wide.count > narrow.count
    assert (wide.best, wide.reach, wide.free) == pytest.approx((narrow.best, narrow.reach, narrow.free))


def test_the_floored_rule_keeps_every_floor_where_it_can() -> None:
    options = {"nothing": {"a": 0.5, "b": 0.5, "c": 0.5}, "open": {"a": 0.9, "b": 0.9, "c": 0.2},
               "share": {"a": 0.6, "b": 0.6, "c": 0.5}}
    floors = options["nothing"]
    assert max(options, key=lambda action: sum(options[action].values())) == "open"
    assert floored(options, floors) == "share"
    assert shortfall(options["open"], floors) == pytest.approx(0.3)
    missing = {"x": {"a": 0.4, "b": 0.9}, "y": {"a": 0.45, "b": 0.5}}
    assert floored(missing, {"a": 0.5, "b": 0.5}) == "y"


def test_a_price_above_the_bound_chooses_as_the_floors_do() -> None:
    random = Random(1)
    for _ in range(200):
        options = {action: {entity: random.random() for entity in "abc"} for action in range(6)}
        floors = options[0]
        price = least_price(options, floors) * 1.001 + 1e-9
        chosen = max(options, key=lambda action: priced(options[action], floors, price))
        assert shortfall(options[chosen], floors) == 0.0
        assert sum(options[chosen].values()) == pytest.approx(sum(options[floored(options, floors)].values()))
