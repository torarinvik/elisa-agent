"""Watched goals, plans and choices of the kernel against the same written in Python (THEORY §90, §92)."""

from __future__ import annotations

import math
from collections.abc import Mapping
from random import Random

import acting_reference as reference
import looking_reference
import pytest

from nca.planner import looking
from nca.planner.horizon import Horizon
from nca.planner.agency import Plans, floored, least_price, meaningful_choice, priced, reachable, shortfall
from nca.planner.wanting import Watching


class World:
    """A random world of labelled states: some moves are sure, some lead on with no chance, and some are certain
    to lead nowhere new."""

    def __init__(self, random: Random, states: int, moves: int) -> None:
        self.moves = tuple(f"move {i}" for i in range(moves))
        self.rows: dict[tuple[object, str], dict[object, float]] = {}
        self.states = [(place, "state") if place % 2 else f"state {place}" for place in range(states)]
        for state in self.states:
            for move in self.moves:
                after = random.sample(self.states, random.randint(1, min(4, states)))
                shares = [random.choice((0., 1., random.random())) for _ in after]
                total = math.fsum(shares) or 1.
                self.rows[state, move] = {target: share / total for target, share in zip(after, shares, strict=True)}
                if not any(shares):
                    self.rows[state, move][after[0]] = 1.
        self.calls = 0

    def model(self, state: object, move: str) -> Mapping[object, float]:
        self.calls += 1
        return self.rows[state, move]


@pytest.mark.parametrize("seed", range(40))
def test_watched_goals_match_the_reference(seed: int) -> None:
    random = Random(seed)
    world = World(random, random.randint(1, 9), random.randint(1, 4))
    goals = {f"goal {i}": random.choice((0., random.random())) for i in range(random.randint(1, 4))} | {"last": 1.}
    values = {(goal, state): random.uniform(-3., 3.) for goal in goals for state in world.states}
    settings = {"sureness": random.choice((0., .2, 3., 40.)), "along": random.random() < .5}
    ours = Watching(goals, world.moves, world.model, lambda goal, state: values[goal, state], **settings)
    theirs = reference.Watching(goals, world.moves, world.model, lambda goal, state: values[goal, state], **settings)
    for _ in range(12):
        state, move, left = random.choice(world.states), random.choice(world.moves), random.randint(1, 5)
        if random.random() < .2:
            goals = {goal: random.random() for goal in reversed(goals)}
            ours.afresh(goals)
            theirs.afresh(goals)
        ours.seen(state, move, left)
        theirs.seen(state, move, left)
        assert ours.weights() == pytest.approx(theirs.weights(), abs=1e-12)
        assert ours.expected(state, left) == pytest.approx(theirs.expected(state, left), abs=1e-12)
        assert ours.chances("last", state, left) == pytest.approx(theirs.chances("last", state, left), abs=1e-12)


@pytest.mark.parametrize("seed", range(40))
def test_plans_and_what_can_be_reached_match_the_reference(seed: int) -> None:
    random = Random(1000 + seed)
    world = World(random, random.randint(1, 9), random.randint(1, 4))
    values = {state: random.choice((0., 1., random.uniform(-3., 3.))) for state in world.states}
    along = random.random() < .5
    ours = Plans(world.moves, world.model, values.__getitem__, along=along)
    theirs = reference.Plans(world.moves, world.model, values.__getitem__, along=along)
    for _ in range(12):
        state, left = random.choice(world.states), random.randint(1, 6)
        assert ours.worth(state, left - 1) == theirs.worth(state, left - 1)
        assert ours.action(state, left) == theirs.action(state, left)
        assert ours.worth_of(state, world.moves[-1], left) == theirs.worth_of(state, world.moves[-1], left)
        assert reachable(state, world.moves, world.model, left - 1) == reference.reachable(
            state, world.moves, world.model, left - 1)


@pytest.mark.parametrize("seed", range(60))
def test_choices_match_the_reference(seed: int) -> None:
    random = Random(2000 + seed)
    worlds = [World(random, 7, 3) for _ in range(3)]
    moves = worlds[0].moves[:random.randint(1, 3)]
    goals = {f"goal {i}": random.choice((0., random.random())) for i in range(random.randint(1, 4))} | {"last": 1.}
    values = {(goal, state): random.choice((0., random.uniform(-3., 3.))) for goal in goals for state in worlds[0].states}
    for steps in (1, 2, 5):
        asked = (random.choice(worlds[0].states), moves, goals, lambda goal, state: values[goal, state], steps)
        models = {"alone": worlds[0].model, "among": worlds[1].model, "held": worlds[2].model,
                  "default": random.choice(worlds[0].moves)}
        assert vars(meaningful_choice(*asked, **models)) == pytest.approx(
            vars(reference.meaningful_choice(*asked, **models)), abs=1e-12)


@pytest.mark.parametrize("seed", range(60))
def test_floors_and_prices_match_the_reference(seed: int) -> None:
    random = Random(3000 + seed)
    entities = ["one", ("two",), 3, "four"][:random.randint(1, 4)]
    drawn = (0., .5, 1., 1. - 1e-10, random.uniform(-2., 2.))
    options = {f"action {i}": {entity: random.choice(drawn) for entity in random.sample([*entities, "free"], len(entities) + 1)}
               for i in range(random.randint(1, 8))}
    floors = {entity: random.choice(drawn) for entity in entities if random.random() < .7}
    assert floored(options, floors) == reference.floored(options, floors)
    assert least_price(options, floors) == reference.least_price(options, floors)
    for levels in options.values():
        assert shortfall(levels, floors) == reference.shortfall(levels, floors)
        assert priced(levels, floors, 3., .01) == reference.priced(levels, floors, 3., .01)
    with pytest.raises(KeyError, match="missing"):
        floored(options, floors | {"missing": 0.})


@pytest.mark.parametrize("seed", range(80))
def test_looks_match_the_reference(seed: int) -> None:
    random = Random(4000 + seed)

    def distribution(count: int) -> list[float]:
        parts = [random.choice((0., 1., random.random())) for _ in range(count - 1)] + [random.random()]
        return [part / math.fsum(parts) for part in parts]

    worlds = random.randint(1, 5)
    belief = distribution(worlds)
    values = {f"action {i}": [random.choice((0., 1., random.uniform(-2., 2.))) for _ in range(worlds)]
              for i in range(random.randint(1, 4))}
    looks = []
    for name in range(random.randint(0, 4)):
        outcomes = random.randint(1, 4)
        looks.append(looking.Look(name, [distribution(outcomes) for _ in range(worlds)], random.choice((0., .01, .5))))
    opportunities = random.randint(0, 3)
    asked = (belief, values)
    assert looking.best(*asked) == looking_reference.best(*asked)
    assert looking.acting(*asked) == looking_reference.acting(*asked)
    assert looking.where_to_look(*asked, looks, opportunities) is looking_reference.where_to_look(*asked, looks, opportunities)
    for action in values:
        assert looking.worth(*asked, action) == looking_reference.worth(*asked, action)
    for look in looks:
        assert looking.look_worth(*asked, look, opportunities) == looking_reference.look_worth(*asked, look, opportunities)
        for outcome in range(len(look.chances[0])):
            if any(weight * row[outcome] for weight, row in zip(belief, look.chances, strict=True)):
                assert looking.after(belief, look, outcome) == looking_reference.after(belief, look, outcome)
            else:
                with pytest.raises(ValueError, match="no chance"):
                    looking.after(belief, look, outcome)
    with pytest.raises(ValueError):
        looking.look_worth(belief, values, looking.Look("broken", [[.5, .6]] * worlds))
    with pytest.raises(ValueError):
        looking.look_worth(belief, values, looking.Look("ragged", [[1.]] * (worlds + 1)))


@pytest.mark.parametrize("seed", range(30))
def test_depths_learned_match_the_reference(seed: int) -> None:
    random = Random(5000 + seed)
    depths = random.sample(range(9), random.randint(1, 4))
    costs = {depth: random.choice((0., .01 * depth, random.random())) for depth in depths}
    settings = {"rate": random.choice((.1, .5, 1.)), "settle": random.randint(1, 3), "check": random.randint(1, 5)}
    learned = Horizon(depths, costs.__getitem__, **settings)
    old = looking_reference.Horizon(depths, costs.__getitem__, **settings)
    for _ in range(200):
        context = random.choice(("one", "two", 3))
        assert learned.depth(context) == old.depth(context)
        if random.random() < .5:
            losses = {depth: random.choice((0., random.random())) for depth in depths if random.random() < .8}
            learned.judged(context, losses)
            old.judged(context, losses)
        assert learned.state(context) == (old.made[context], {depth: old.loss[context, depth] for depth in sorted(depths)
                                                               if (context, depth) in old.loss})


def test_a_refused_audit_leaves_no_context_behind() -> None:
    learned = Horizon([0, 1], float)
    with pytest.raises(ValueError, match="outside the installed model"):
        learned.judged("first", {2: 0.})
    with pytest.raises(ValueError, match="invalid depth"):
        learned.judged("first", {1: -1.})
    assert learned.state("first") == (0, {})
    assert learned.depth("second") == 1 and learned.state("second") == (1, {})


def test_the_model_is_asked_once_for_each_state_and_move() -> None:
    world = World(Random(5), 6, 3)
    plans = Plans(world.moves, world.model, lambda state: 1.)
    for left in (4, 6, 6, 2):
        for state in world.states:
            plans.worth(state, left)
    assert world.calls == len(world.rows)


def test_a_deep_question_needs_no_deep_stack() -> None:
    plans = Plans((1, 2), lambda state, move: {(state + move) % 50: 1.}, float)
    assert plans.worth(0, 20_000) == 49.


def test_refusals_leave_the_weights_and_errors_of_the_caller_pass() -> None:
    def model(state: int, move: int) -> dict[int, float]:
        if state == 9:
            raise LookupError("no such state")
        return {state + move: 1.}

    watching = Watching({"high": 1., "low": 1.}, (1, 2), model,
                        lambda goal, state: state if goal == "high" else -state, sureness=1.)
    watching.seen(0, 2, 1)
    before = watching.weights()
    assert before["high"] > .5
    with pytest.raises(LookupError, match="no such state"):
        watching.seen(7, 2, 3)
    with pytest.raises(ValueError, match="at least one step"):
        watching.seen(0, 2, 0)
    with pytest.raises(KeyError):
        watching.seen(0, 3, 1)
    with pytest.raises(ValueError, match="finite"):
        Watching({"only": 1.}, (1, 2), model, lambda goal, state: math.inf, sureness=1.).seen(0, 1, 1)
    assert watching.weights() == before
    watching.seen(0, 2, 1)
    assert watching.weights()["high"] > before["high"]


def test_plans_without_the_kernel_say_what_to_build(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NCA_NATIVE", "0")
    with pytest.raises(RuntimeError, match=r"python -m nca\.native nca\.native\.acting"):
        Plans((1,), lambda state, move: {state: 1.}, float)
