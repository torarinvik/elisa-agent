"""Acting on what is believed (THEORY §89): looking, branching plans, forecasts, waypoints and depth."""
from array import array
from collections.abc import Callable, Hashable, Iterator
import itertools
import math
import pickle
from random import Random
from typing import Any

import pytest
from reference.foretelling import ScoredForetelling

from nca import native
from nca.evidence.explanations import OPEN
from nca.planner.branching import Belief, Branch, Branching, ContingentModel, Transition, narrowed, outcomes, rollout
from nca.planner.dynamics import plan_actions
from nca.planner.foretelling import Forecast, Foretelling
from nca.planner.horizon import AdaptivePlanner, DepthAudit, Horizon, hindsight
from nca.planner.looking import Look, acting, after, best, look_worth, where_to_look
from nca.planner.waypoints import Waypoints, plan_through
from nca.runtime import BudgetExceeded


@pytest.mark.parametrize("share", [0.0, 0.04])
def test_native_forecast_episode_matches_interactive_scoring(share: float) -> None:
    if native.load("forecasting") is None:
        pytest.skip("requires the native forecasting extension")
    source = Foretelling({
        "fixed": lambda _: {0: .75, 1: .25},
        "act": lambda action: {0: .9, 1: .1} if action == "left" else {0: .1, 1: .9},
        "certain": lambda _: {1: 1.},
    }, open=math.log(.5), share=share, least=1e-12)
    source.foretell("left")
    source.seen(0)
    batch = source.prepare(("left", "right"), (0, 1))
    for episode in (
        [("left", 0), ("right", 1), ("left", None), ("right", 0)] * 50,
        [("right", 1), ("left", 1), ("left", None)] * 50,
    ):
        actual = batch.score(episode)
        surprises = []
        for action, outcome in episode:
            source.foretell(action)
            surprises.append(source.seen(outcome))
        assert actual == pytest.approx(math.fsum(surprises), rel=1e-12)
        assert batch.weights() == pytest.approx(source.weights(), rel=1e-12)
    before = batch.weights()
    with pytest.raises(ValueError, match="invalid installed forecast or episode"):
        batch.score_encoded(array("q", [0, 0, 1, 2]))
    assert batch.weights() == before


def test_forecast_stream_packs_once_and_commits_only_complete_episodes() -> None:
    if native.load("forecasting") is None:
        pytest.skip("requires the native forecasting extension")
    source = Foretelling({"fixed": lambda _: {0: .75, 1: .25}}, open=math.log(.5))
    batch = source.prepare(("a",), (0, 1))
    reference = source.prepare(("a",), (0, 1))

    def pairs() -> Iterator[list[Hashable | None]]:
        row: list[Hashable | None] = ["a", None]
        for value in (0, 1, None) * 100:
            row[1] = value
            yield row

    assert batch.score(pairs()) == reference.score_encoded(array("q", [0, 0, 0, 1, 0, -1] * 100))
    before = batch.weights()

    def broken() -> Iterator[tuple[str, int]]:
        yield from [("a", 1)] * 129
        raise KeyError("interrupted")

    with pytest.raises(KeyError, match="interrupted"):
        batch.score(broken())
    with pytest.raises(ValueError, match="undeclared"):
        batch.score(itertools.chain([("a", 1)] * 129, [("unknown", None)], broken()))
    with pytest.raises(TypeError):
        batch.score([("a", [])])
    with pytest.raises(ValueError):
        batch.score([iter(("a", 0, 1))])
    assert batch.score([]) == 0.0 and batch.weights() == before


def test_native_forecast_snapshot_and_impossible_observation() -> None:
    if native.load("forecasting") is None:
        pytest.skip("requires the native forecasting extension")
    mutable = {0: 1., 1: 0.}
    source = Foretelling({"model": lambda _: mutable}, open=-math.inf)
    batch = source.prepare((0,), (0, 1))
    mutable[0], mutable[1] = 0., 1.
    assert batch.score([(0, 0)]) == pytest.approx(-math.log(.9))
    assert batch.weights() == {OPEN: 0., "model": 1.}
    open_only = Foretelling({}, open=-math.inf).prepare((0,), (0, 1))
    with pytest.raises(ValueError, match="no explanation"):
        open_only.score([(0, None), (0, 1)])
    assert open_only.weights() == {OPEN: 1.}

VALUES = {"left": [1.0, 1.0, 0.0, 0.0], "right": [0.0, 0.0, 1.0, 1.0]}
WHICH_SIDE = Look("side", [[1.0, 0.0], [1.0, 0.0], [0.0, 1.0], [0.0, 1.0]], price=0.1)
WHICH_WITHIN = Look("within", [[1.0, 0.0], [0.0, 1.0], [1.0, 0.0], [0.0, 1.0]], price=0.0)


def test_a_look_is_taken_only_where_it_can_change_the_choice() -> None:
    """Both looks halve the uncertainty; only the one that tells the sides apart is worth anything (89.1, 89.2)."""
    belief = [0.25] * 4
    assert look_worth(belief, VALUES, WHICH_WITHIN) == pytest.approx(0.0)
    assert look_worth(belief, VALUES, WHICH_SIDE) == pytest.approx(0.5 - 0.1)
    assert where_to_look(belief, VALUES, [WHICH_WITHIN, WHICH_SIDE]) is WHICH_SIDE
    assert where_to_look([0.75, 0.2, 0.03, 0.02], VALUES, [WHICH_SIDE]) is None
    assert best(after(belief, WHICH_SIDE, 1), VALUES) == "right"


def test_a_free_look_never_lowers_what_acting_is_worth() -> None:
    random = Random(3)
    for _ in range(200):
        worlds, outcomes_count = random.randint(1, 5), random.randint(1, 4)
        raw = [random.random() for _ in range(worlds)]
        belief = [value / sum(raw) for value in raw]
        rows = [[random.random() + 1e-9 for _ in range(outcomes_count)] for _ in range(worlds)]
        look = Look("any", [[value / sum(row) for value in row] for row in rows])
        values = {action: [random.uniform(-1, 1) for _ in range(worlds)] for action in range(3)}
        assert look_worth(belief, values, look) >= -1e-12
        assert acting(belief, values) == pytest.approx(max(
            sum(weight * value for weight, value in zip(belief, row, strict=True)) for row in values.values()))


def two_doors(world: str, state: str, action: str) -> tuple[str, str, float]:
    """Two doors, one open: walking to the open one pays 1, to the shut one costs 1; peeking costs 0.05."""
    if state != "hall":
        return state, "nothing", 0.0
    if action == "peek":
        return "hall", world, -0.05
    return ("through", "open", 1.0) if action == world else ("hall", "shut", -1.0)


def test_a_plan_that_peeks_first_beats_walking_blind() -> None:
    planner = Branching(["peek", "left", "right"], two_doors, leaf=lambda belief: 0.0)
    belief = {("left", "hall"): 0.5, ("right", "hall"): 0.5}
    plan = planner.plan(belief, depth=2)
    assert plan.action == "peek" and plan.worth == pytest.approx(0.95)
    assert plan.then["left"].action == "left" and plan.then["right"].action == "right"
    blind = max(outcomes(belief, door, two_doors)[0] for door in ("left", "right"))
    assert blind == pytest.approx(0.0)


def test_branching_is_never_worse_than_one_sequence() -> None:
    """89.3 over random worlds of three states, two actions and two outcomes."""
    random = Random(5)
    for _ in range(40):
        table = {(world, state, action): (random.randrange(3), random.randrange(2), random.uniform(-1, 1))
                 for world in range(2) for state in range(3) for action in range(2)}

        def step(world: int, state: int, action: int, table: dict = table) -> tuple[int, int, float]:
            return table[(world, state, action)]

        belief = {(0, 0): 0.4, (1, 0): 0.6}
        tree = Branching([0, 1], step, leaf=lambda belief: 0.0).plan(belief, depth=3)
        sequences = []
        for sequence in itertools.product(range(2), repeat=3):
            total = 0.0
            for (world, state), weight in belief.items():
                for action in sequence:
                    state, _, paid = step(world, state, action)
                    total += weight * paid
            sequences.append(total)
        assert tree.worth >= max(sequences) - 1e-12


def test_a_rollout_counts_what_its_policy_learns_and_a_plan_over_it_is_never_worse() -> None:
    """Valued at nothing beyond the horizon, one step ahead cannot see that peeking pays; valued by the rollout
    of a policy that walks to the likeliest door, it peeks where that is worth more than the policy (89.8)."""
    belief = {("left", "hall"): 0.5, ("right", "hall"): 0.5}

    def likeliest(held: object) -> str:
        weights: dict[str, float] = {}
        for (world, _), weight in held.items():  # type: ignore[attr-defined]
            weights[world] = weights.get(world, 0.0) + weight
        return max(sorted(weights), key=weights.__getitem__)

    walking = rollout(belief, likeliest, two_doors, steps=3)
    assert walking == pytest.approx(0.5 * 1.0 + 0.5 * (-1.0 + 1.0))
    assert narrowed(belief, "left", "shut", two_doors) == {("right", "hall"): 1.0}
    blind = Branching(["peek", "left", "right"], two_doors, leaf=lambda held: 0.0).plan(belief, depth=1)
    ahead = Branching(["peek", "left", "right"], two_doors,
                      leaf=lambda held: rollout(held, likeliest, two_doors, steps=3)).plan(belief, depth=1)
    assert blind.action != "peek" and ahead.action == "peek"
    assert ahead.worth >= walking


def test_branching_keeps_to_its_budget() -> None:
    planner = Branching(["peek", "left", "right"], two_doors, leaf=lambda belief: 0.0, budget=5)
    with pytest.raises(BudgetExceeded):
        planner.plan({("left", "hall"): 0.5, ("right", "hall"): 0.5}, depth=3)


def test_native_contingent_search_matches_recursive_policy_tree() -> None:
    if native.load("branching") is None:
        pytest.skip("requires the native branching extension")
    random = Random(95)
    pairs: list[tuple[Hashable, Hashable]] = [(world, state) for world in range(3) for state in range(3)]

    def same_tree(actual: Branch[int, int], expected: Branch[int, int]) -> None:
        assert actual.action == expected.action
        assert actual.worth == pytest.approx(expected.worth, abs=1e-12)
        assert actual.then.keys() == expected.then.keys()
        for observation in expected.then:
            same_tree(actual.then[observation], expected.then[observation])

    for _ in range(24):
        table = {(world, state, action): (random.randrange(3), random.randrange(3), random.uniform(-1, 1))
                 for world, state in pairs for action in range(3)}
        leaves = {pair: random.uniform(-2, 2) for pair in pairs}

        def step(world: Hashable, state: Hashable, action: int) -> tuple[int, int, float]:
            return table[world, state, action]

        def leaf(belief: Belief) -> float:
            return math.fsum(leaves[world, state] * weight for (world, state), weight in belief.items())

        models = ContingentModel(pairs, (0, 1, 2), step, leaves, discount=.8)
        reference = Branching((0, 1, 2), step, leaf, discount=.8)
        for depth in range(4):
            belief = {(0, 1): .375, (0, 2): .125, (1, 0): .5, (2, 0): 0.}
            expected = reference.plan(belief, depth)
            decision = models.decide(belief, depth)
            assert decision.action == expected.action
            assert decision.worth == pytest.approx(expected.worth, abs=1e-12)
            same_tree(models.plan(belief, depth), expected)


def test_native_contingent_search_counts_the_budget_and_supports_deep_horizons() -> None:
    if native.load("branching") is None:
        pytest.skip("requires the native branching extension")
    model = ContingentModel(((0, 0),), ("stay",), lambda *_: (0, 0, .125), {(0, 0): 1.})
    decision = model.decide_encoded([1.], 5000, budget=5000)
    assert decision.action == "stay" and decision.worth == 626. and decision.steps == 5000
    plan = model.plan_encoded([1.], 5000, budget=5000)
    for _ in range(5000):
        assert plan.action == "stay"
        plan = plan.then[0]
    assert plan.action is None and plan.worth == 1.
    with pytest.raises(BudgetExceeded):
        model.decide_encoded([1.], 5000, budget=4999)
    with pytest.raises(ValueError):
        model.decide_encoded([float("nan")], 1)


def test_a_contingent_model_refuses_what_is_no_step_and_passes_on_the_errors_of_the_caller() -> None:
    if native.load("branching") is None:
        pytest.skip("requires the native branching extension")

    def fails(_world: Hashable, _state: Hashable, _action: str) -> tuple[Hashable, int, float]:
        raise LookupError("no such step")

    pairs, leaves = ((0, 0),), {(0, 0): 0.}
    with pytest.raises(LookupError, match="no such step"):
        ContingentModel(pairs, ("stay",), fails, leaves)
    with pytest.raises(LookupError, match="no such step"):
        ContingentModel.stochastic(pairs, ("stay",), fails, leaves)
    with pytest.raises(ValueError, match="leaves the installed"):
        ContingentModel(pairs, ("stay",), lambda *_: (1, 0, 0.), leaves)
    longer: Any = (0, 0, 0., 0.)
    with pytest.raises(ValueError, match="invalid contingent model"):
        ContingentModel(pairs, ("stay",), lambda *_: longer, leaves)
    with pytest.raises(TypeError):
        ContingentModel(pairs, ("stay",), lambda *_: (0, 0, "much"), leaves)  # type: ignore[arg-type,return-value]
    for discount in (0., 1.5, math.nan):
        with pytest.raises(ValueError):
            ContingentModel(pairs, ("stay",), lambda *_: (0, 0, 0.), leaves, discount=discount)
    with pytest.raises(ValueError):
        ContingentModel((), ("stay",), lambda *_: (0, 0, 0.), {})


def test_stochastic_branching_conditions_on_noisy_observations_and_charges_edges() -> None:
    if native.load("branching") is None:
        pytest.skip("requires the native branching extension")
    pairs = (("left", 0), ("right", 0))

    def step(world: Hashable, state: Hashable, action: str) -> list[Transition[str]]:
        if action == "peek":
            wrong = "right" if world == "left" else "left"
            return [Transition(state, str(world), 0., .75), Transition(state, wrong, 0., .25),
                    Transition(state, "impossible", 0., 0.)]
        return [Transition(state, "nothing", 1. if action == world else -1., 1.)]

    model = ContingentModel.stochastic(pairs, ("peek", "left", "right"), step,
                                      dict.fromkeys(pairs, 0.), discount=.8)
    decision = model.decide_encoded([.5, .5], 2, budget=40)
    assert decision.action == "peek" and decision.steps == 40
    assert decision.worth == pytest.approx(.4)
    plan = model.plan_encoded([.5, .5], 2, budget=40)
    assert plan.then.keys() == {"left", "right"}
    assert {label: continuation.action for label, continuation in plan.then.items()} == {
        "left": "left", "right": "right",
    }
    assert plan.then["left"].worth == pytest.approx(.5)
    with pytest.raises(BudgetExceeded):
        model.plan_encoded([.5, .5], 2, budget=39)
    belief: Belief = {pair: .5 for pair in pairs}
    with pytest.raises(BudgetExceeded):
        model.retain(belief, 2, budget=39)
    retained = model.retain(belief, 2, budget=40)
    assert retained.decision == decision
    del model
    left, right, impossible, nothing = map(retained.observations.index, ("left", "right", "impossible", "nothing"))
    selected = array("q", [99]) * 7
    retained.actions_after([left, right, impossible, left, nothing, right, nothing, left, -1],
                           [0, 1, 2, 3, 5, 8, 9], selected)
    assert [retained.actions[i] for i in selected[:3]] == ["peek", "left", "right"]
    assert list(selected[3:]) == [retained.UNSUPPORTED, retained.TERMINAL, retained.UNSUPPORTED,
                                 retained.UNSUPPORTED]
    previous = selected[:]
    for ends in ([0, 1, 2, 3, 2, 3, 3], [-1, 0, 0, 0, 0, 0, 3], [3], [0] * 7):
        with pytest.raises(ValueError):
            retained.actions_after([left, right, impossible], ends, selected)
        assert selected == previous
    with pytest.raises(ValueError):
        retained.actions_after([left] * 7, selected, selected)
    assert selected == previous


def test_stochastic_branching_keeps_a_policy_for_underflowing_positive_mass() -> None:
    if native.load("branching") is None:
        pytest.skip("requires the native branching extension")
    def step(world: Hashable, state: Hashable, _action: int) -> list[Transition[str]]:
        if world == "small":
            return [Transition(state, "rare", 0., 1e-250), Transition(state, "usual", 0., 1.)]
        return [Transition(state, "usual", 0., 1.)]

    model = ContingentModel.stochastic((("small", 0), ("large", 0)), (0,), step,
                                      {("small", 0): 5., ("large", 0): 1.})
    plan = model.plan_encoded([1e-100, 1.], 1)
    assert plan.worth == pytest.approx(1.)
    assert plan.then["rare"].worth == pytest.approx(5.)
    with pytest.raises(ValueError, match="invalid contingent model"):
        invalid = ContingentModel.stochastic(((0, 0),), (0,),
                                            lambda *_: [Transition(0, 0, 0., .25)], {(0, 0): 0.})
        invalid.decide_encoded([1.], 1)


def test_underflowing_branch_mass_can_still_contribute_a_representable_value() -> None:
    if native.load("branching") is None:
        pytest.skip("requires the native branching extension")

    def step(world: Hashable, state: Hashable, _action: int) -> list[Transition[str]]:
        if world == "small" and state == 0:
            return [Transition(0, "rare", 0., 1e-150), Transition(1, "usual", 0., 1.)]
        return [Transition(state, "usual", 0., 1.)]

    model = ContingentModel.stochastic((("small", 0), ("small", 1), ("large", 0)), (0,), step,
                                      {("small", 0): 1e307, ("small", 1): 0., ("large", 0): 0.})
    plan = model.plan_encoded([1e-200, 0., 1.], 1)
    assert plan.worth == pytest.approx(1e-43, rel=1e-12, abs=0.)
    assert plan.then["rare"].worth == pytest.approx(1e307)


def test_forecasts_are_sealed_before_the_outcome_and_tell_models_apart() -> None:
    random = Random(1)
    models = {"fair": lambda action: {"heads": 0.5, "tails": 0.5},
              "loaded": lambda action: {"heads": 0.9, "tails": 0.1}}
    foretelling = Foretelling(models, open=math.log(0.5))
    with pytest.raises(ValueError):
        foretelling.seen("heads")
    for _ in range(60):
        foretelling.foretell("toss")
        with pytest.raises(ValueError):
            foretelling.foretell("toss")
        foretelling.seen("heads" if random.random() < 0.9 else "tails")
    assert foretelling.best() == "loaded" and not foretelling.unforeseen(0.5)
    assert {forecast.model for forecast in foretelling.record} == {"fair", "loaded"}


class Drawn:
    """A model whose chances for each action are drawn from a seed, and may leave outcomes out."""

    def __init__(self, seed: str) -> None:
        self.seed = seed

    def __call__(self, action: object) -> dict[Hashable, float]:
        random = Random(f"{self.seed}{action}")
        labels = random.sample("abcd", random.randint(0, 4))
        parts = [random.choice([0.0, random.random()]) for _ in labels]
        return {label: part / (sum(parts) or 1.0) for label, part in zip(labels, parts, strict=True)}


@pytest.mark.parametrize("seed", range(60))
def test_foretelling_is_scored_as_the_reference(seed: int) -> None:
    random = Random(seed)
    models: dict[Hashable, Drawn] = {f"m{place}": Drawn(f"{seed}/{place}") for place in range(random.randint(0, 4))}
    broad, least, share = random.choice([-1.4, 0.0, -math.inf]), random.choice([1e-6, 1.0]), random.choice([0.0, 0.1])
    reference = ScoredForetelling(models, open=broad, least=least, share=share)
    kept = Foretelling(models, open=broad, least=least, share=share)
    for step in range(20):
        action, outcome = random.choice("xyz"), random.choice(["a", "b", "c", "d", "e", None])
        assert {name: dict(row) for name, row in kept.foretell(action).items()} == {
            name: dict(row) for name, row in reference.foretell(action).items()}
        # A copy goes on between a forecast and its outcome.
        kept = pickle.loads(pickle.dumps(kept))
        try:
            surprise = reference.seen(outcome)
        except ValueError as error:
            with pytest.raises(ValueError, match=str(error)):
                kept.seen(outcome)
            break
        assert kept.seen(outcome) == surprise
        assert kept.weights() == reference.beliefs.weights() and kept.best() == reference.beliefs.best()
        if random.random() < 0.1:
            newcomer = Drawn(f"{seed}n{step}")
            kept.propose(f"n{step}", newcomer, 0.4)
            reference.propose(f"n{step}", newcomer, 0.4)
        if random.random() < 0.1 and reference.beliefs.named:
            name = random.choice(list(reference.beliefs.named))
            kept.drop(name)
            reference.drop(name)

    def rows(record: list[Forecast]) -> list[tuple[object, ...]]:
        return [(row.model, row.action, dict(row.chances), row.outcome, row.score) for row in record if row.outcome is not None]

    assert rows(kept.record) == rows(reference.record)


def test_foretelling_refuses_what_it_cannot_score_and_changes_nothing() -> None:
    models: dict[Hashable, Callable[[object], dict[Hashable, float]]] = {
        "fine": lambda _: {"a": 1.0}, "odd": lambda action: {"a": 1.5 if action == "bad" else 0.5}}
    foretelling = Foretelling(models, open=math.log(0.5))
    before = foretelling.weights()
    with pytest.raises(ValueError, match="outside"):
        foretelling.foretell("bad")
    foretelling.foretell("good")
    for refused in (foretelling.take_record, lambda: foretelling.drop("odd"), lambda: foretelling.propose("new", lambda _: {})):
        with pytest.raises(ValueError, match="has not been seen"):
            refused()
    assert foretelling.seen(None) == 0.0 and foretelling.weights() == before and not foretelling.record
    foretelling.foretell("good")
    foretelling.seen("a")
    assert len(foretelling.take_record()) == 2 and not foretelling.record
    for terms in ({"open": 0.1}, {"open": -1.0, "least": 0.0}, {"open": -1.0, "share": 1.0}):
        with pytest.raises(ValueError):
            Foretelling(models, **terms)


def test_none_of_the_models_foretelling_well_calls_for_planning_again() -> None:
    models = {"always heads": lambda action: {"heads": 0.99, "tails": 0.01}}
    foretelling = Foretelling(models, open=math.log(0.5))
    for _ in range(20):
        foretelling.foretell("toss")
        foretelling.seen("tails")
    assert foretelling.best() is OPEN and foretelling.unforeseen(0.9)


ROOMS, SIDE = 6, 7


def rooms(state: tuple[int, int], action: tuple[int, int]) -> tuple[int, int]:
    """A square of rooms of side 7, each wall between two rooms with one door in its middle."""
    x, y = state[0] + action[0], state[1] + action[1]
    if not (0 <= x < ROOMS * SIDE and 0 <= y < ROOMS * SIDE):
        return state
    if (x % SIDE == 0 and x > 0 and action[0] != 0 and y % SIDE != SIDE // 2) or (
            y % SIDE == 0 and y > 0 and action[1] != 0 and x % SIDE != SIDE // 2):
        return state
    return (x, y)


MOVES = [(1, 0), (-1, 0), (0, 1), (0, -1)]


def test_waypoints_learned_from_earlier_ways_reach_a_goal_for_less_search() -> None:
    random = Random(2)
    waypoints = Waypoints()
    far = ROOMS * SIDE - 2

    def near_goal(state: tuple[int, int]) -> bool:
        return state[0] >= far - 1 and state[1] >= far - 1

    for _ in range(30):
        start = (random.randrange(ROOMS * SIDE), random.randrange(ROOMS * SIDE))
        way = [start]
        plan = plan_actions(start, near_goal, MOVES, rooms, key=lambda state: state, max_calls=10 ** 6,
                            max_states=10 ** 6) or []
        for action in plan:
            way.append(rooms(way[-1], action))
        waypoints.learn(way)
    doors = waypoints.most(2 / waypoints.ways)
    last_room = (ROOMS - 1) * SIDE
    assert {(last_room, last_room + SIDE // 2), (last_room + SIDE // 2, last_room)} & doors.keys()
    calls = {"flat": 0, "legs": 0}

    def counted(name: str) -> object:
        def predict(state: tuple[int, int], action: tuple[int, int]) -> tuple[int, int]:
            calls[name] += 1
            return rooms(state, action)
        return predict

    start = (1, 1)
    flat = plan_actions(start, near_goal, MOVES, counted("flat"), key=lambda state: state, max_calls=10 ** 6,
                        max_states=10 ** 6)
    way = plan_through(start, near_goal, MOVES, counted("legs"), lambda state: state, doors, reach=SIDE + 1,
                       max_calls=10 ** 6)
    assert flat is not None and way is not None
    state = start
    for action in way:
        state = rooms(state, action)
    assert near_goal(state)
    assert calls["legs"] < calls["flat"], calls


def test_the_horizon_looks_deep_only_where_deep_looks_have_helped() -> None:
    horizon = Horizon([0, 2, 6], cost=lambda depth: 0.01 * depth)
    for _ in range(40):
        for context, deep_helps in (("trap", True), ("open", False)):
            if horizon.depth(context) == horizon.deepest:
                values = {"safe": 1.0, "greedy": 0.2 if deep_helps else 1.0}
                choices = {0: "greedy", 2: "greedy", 6: "safe"} if deep_helps else {0: "greedy", 2: "safe", 6: "safe"}
                horizon.judged(context, hindsight(choices, values))
    assert horizon.state("trap")[1][0] == pytest.approx(0.8) and horizon.state("open")[1][0] == pytest.approx(0.0)
    picked = {context: [horizon.depth(context) for _ in range(9)] for context in ("trap", "open")}
    assert set(picked["open"]) <= {0, 6} and picked["open"].count(0) >= 8
    assert set(picked["trap"]) == {6}


def test_forecast_probabilities_cannot_be_revised() -> None:
    chances = {"a": 0.01, "b": 0.99}
    forecasts = Foretelling({"model": lambda _: chances}, open=math.log(0.5))
    published = forecasts.foretell("act")
    chances.update(a=0.99, b=0.01)
    with pytest.raises(TypeError):
        published["model"]["a"] = 0.99  # type: ignore[index]
    forecasts.seen("a")
    record, = forecasts.record
    assert record.score == pytest.approx(math.log(0.01))
    assert record.chances["a"] == 0.01
    with pytest.raises(TypeError):
        record.chances["a"] = 0.99  # type: ignore[index]


def test_close_beliefs_can_reverse_the_best_action() -> None:
    planner = Branching(["left", "right"], two_doors, leaf=lambda _: 0.0)
    low, high = 0.5 - 1e-13, 0.5 + 1e-13
    assert planner.plan({("left", "hall"): high, ("right", "hall"): low}, 1).action == "left"
    assert planner.plan({("left", "hall"): low, ("right", "hall"): high}, 1).action == "right"


def test_waypoints_accept_initial_goal_without_spending() -> None:
    assert plan_through(0, lambda s: s == 0, [1], int.__add__, int, {}, reach=1, max_calls=0) == []


def test_dead_end_waypoint_does_not_discard_a_truncated_search() -> None:
    def step(state: int, action: int) -> int:
        return state if state == -1 else state + action

    assert plan_through(0, lambda s: s == 2, [-1, 1], step, int, {-1: 0.0},
                        reach=1, max_calls=10) == [1, 1]
    with pytest.raises(BudgetExceeded):
        plan_through(0, lambda s: s == 2, [-1, 1], step, int, {-1: 0.0}, reach=1, max_calls=9)


def test_native_horizon_keeps_context_state_and_audits_in_order() -> None:
    if native.load("horizon") is None:
        pytest.skip("requires the native horizon extension")
    reference = Horizon([0, 2, 7], lambda depth: depth * .03, rate=.2, settle=2, check=7)
    contexts = ("left", "right", "unseen")
    reference.depth("left")
    reference.judged("left", {0: .5, 7: 0.})
    native_batch = reference.prepare(contexts)
    random = Random(89)
    for _ in range(4):
        episode = []
        expected = []
        for index in range(51):
            context = contexts[random.randrange(2)]
            expected.append(reference.depth(context))
            audit = None
            if index % 3 == 0:
                best = float(random.randrange(5))
                choices = {0: best - random.randrange(4) * .2, 7: best}
                if index % 2 == 0:
                    choices[2] = best - .05
                audit = DepthAudit(best, choices)
                reference.judged(context, {depth: best - worth for depth, worth in choices.items()})
            episode.append((context, audit))
        assert list(native_batch.run(episode)) == expected
        for context in contexts:
            visits, losses = native_batch.state(context)
            made, known = reference.state(context)
            assert visits == made
            assert losses == pytest.approx(known)
    native_batch.judge("unseen", DepthAudit(3., {2: 2., 7: 3.}))
    assert native_batch.state("unseen") == (0, {2: 1., 7: 0.})


def test_prepared_horizon_owns_inputs_and_recomputes_decisions() -> None:
    if native.load("horizon") is None:
        pytest.skip("requires the native horizon extension")
    batch = Horizon([0, 1], float, settle=1, check=3).prepare(("room",))
    choices = {0: 1., 1: 1.}
    replay = batch.prepare_episode(iter([("room", DepthAudit(1., choices))]))
    choices.clear()
    assert batch.state("room") == (0, {})
    first = replay()
    assert batch.state("room") == (1, {0: 0., 1: 0.})
    assert [list(replay()) for _ in range(3)] == [[0], [0], [1]]
    assert list(first) == [1]
    before = batch.state("room")
    invalid = batch.prepare_episode([("room", None), ("room", DepthAudit(1., {0: 2.}))])
    with pytest.raises(ValueError):
        invalid()
    assert batch.state("room") == before


def test_horizon_packing_preserves_host_errors_before_publishing_visits() -> None:
    if native.load("horizon") is None:
        pytest.skip("requires the native horizon extension")
    batch = Horizon([0, 1], float).prepare(("room",))
    failure = RuntimeError("interrupted episode")

    def interrupted() -> Iterator[tuple[str, DepthAudit | None]]:
        yield "room", DepthAudit(1., {1: 1.})
        raise failure

    with pytest.raises(RuntimeError) as caught:
        batch.run(interrupted())
    assert caught.value is failure
    with pytest.raises(TypeError):
        batch.run([("room", None), ("room", DepthAudit(1., {1: "bad"}))])  # type: ignore[dict-item]
    with pytest.raises(ValueError):
        batch.run([("room", DepthAudit(1., {1: -math.inf}))])
    assert batch.state("room") == (0, {})
    assert list(batch.run(iter([("room", None)]))) == [1]


def test_native_horizon_rejects_late_invalid_data_without_mutating_state() -> None:
    if native.load("horizon") is None:
        pytest.skip("requires the native horizon extension")
    reference = Horizon([0, 3], lambda depth: float(depth))
    reference.resume("limit", (1 << 63) - 2)
    batch = reference.prepare(("normal", "limit"))
    result = array("q", [99, 99])
    with pytest.raises(ValueError, match="invalid depth"):
        batch.run_encoded([0, 0], [0, 1], [1., 1.], [0., 1., 2., 1.], result)
    assert list(result) == [99, 99]
    assert batch.state("normal") == (0, {})
    with pytest.raises(OverflowError, match="counter exhausted"):
        batch.run_encoded([1, 1], [], [], [], result)
    assert list(result) == [99, 99]
    assert batch.state("limit") == ((1 << 63) - 2, {})


@pytest.mark.parametrize("noisy", [False, True])
def test_adaptive_planner_audits_shallow_actions_at_the_deep_horizon(noisy: bool) -> None:
    if native.load("adaptive") is None or native.load("branching") is None or native.load("horizon") is None:
        pytest.skip("requires the native adaptive planner")
    pairs = (("left", 0), ("right", 0))

    def step(world: Hashable, state: Hashable, action: str) -> tuple[Hashable, str, float]:
        if action == "peek":
            return state, str(world), 0.
        return state, "no information", 1. if action == world else -1.

    def stochastic_step(world: Hashable, state: Hashable, action: str) -> list[Transition[str]]:
        after, observation, reward = step(world, state, action)
        if action == "peek":
            wrong = "right" if world == "left" else "left"
            return [Transition(after, observation, reward, .75), Transition(after, wrong, reward, .25)]
        return [Transition(after, observation, reward, 1.)]

    horizon = Horizon([0, 1, 2], lambda depth: .04 * depth, settle=1, check=4)
    batch = horizon.prepare(("known", "uncertain"))
    actions, leaves = ("left", "right", "peek"), dict.fromkeys(pairs, 0.)
    model = (ContingentModel.stochastic(pairs, actions, stochastic_step, leaves, discount=.9)
             if noisy else ContingentModel(pairs, actions, step, leaves, discount=.9))
    adaptive = AdaptivePlanner(batch, model, reflex="right")
    known = {("left", 0): 1.}
    uncertain = {("left", 0): .5, ("right", 0): .5}
    episode = [("known", known), ("uncertain", uncertain), ("known", known), ("uncertain", uncertain)]
    limit = 48 if noisy else 30
    with pytest.raises(BudgetExceeded):
        adaptive.run(episode, budget=limit - 1)
    assert batch.state("known") == batch.state("uncertain") == (0, {})
    decisions = adaptive.run(episode, budget=limit)
    assert decisions.depths == [2, 2, 1, 2]
    assert [decisions.action(index) for index in range(4)] == ["left", "peek", "left", "peek"]
    peak = .45 if noisy else .9
    assert decisions.values == pytest.approx([1.9, peak, 1., peak])
    assert decisions.steps == ([24, 48, 4, 48] if noisy else [15, 30, 3, 30])
    for context, losses in [("known", {0: 2., 1: 0., 2: 0.}), ("uncertain", {0: peak, 1: peak, 2: 0.})]:
        count, actual = batch.state(context)
        assert count == 2
        assert actual == pytest.approx(losses)


@pytest.mark.parametrize("noisy", [False, True])
def test_adaptive_simulation_conditions_on_realized_observations(noisy: bool) -> None:
    if native.load("adaptive") is None or native.load("branching") is None or native.load("horizon") is None:
        pytest.skip("requires the native adaptive planner")
    pairs = (("left", 0), ("right", 0))

    def step(world: Hashable, state: Hashable, action: str) -> tuple[Hashable, str, float]:
        if action == "peek":
            return state, str(world), 0.
        return state, "quiet", 1. if action == world else -1.

    def stochastic(world: Hashable, state: Hashable, action: str) -> list[Transition[str]]:
        after, observation, reward = step(world, state, action)
        if action == "peek":
            wrong = "left" if world == "right" else "right"
            return [Transition(after, observation, reward, .75), Transition(after, wrong, reward, .25)]
        return [Transition(after, observation, reward, 1.)]

    actions, leaves = ("left", "right", "peek"), dict.fromkeys(pairs, 0.)
    model = (ContingentModel.stochastic(pairs, actions, stochastic, leaves, discount=.9)
             if noisy else ContingentModel(pairs, actions, step, leaves, discount=.9))
    horizon = Horizon([0, 1, 2], lambda depth: .02 * depth, rate=1., settle=1, check=4).prepare(("room",))
    adaptive = AdaptivePlanner(horizon, model, reflex="right")
    if noisy:
        with pytest.raises(ValueError, match="invalid adaptive"):
            adaptive.simulate(["room"] * 3, dict.fromkeys(pairs, .5), ("right", 0), draws=(.1, .2, 1.))
        assert horizon.state("room") == (0, {})
    simulation = adaptive.simulate(["room"] * 3, dict.fromkeys(pairs, .5), ("right", 0),
                                   draws=(.1, .2, .3) if noisy else ())
    assert simulation.decisions.depths == [2, 2, 0]
    assert [simulation.decisions.action(i) for i in range(3)] == ["peek", "right", "right"]
    assert [simulation.observation(i) for i in range(3)] == ["right", "quiet", "quiet"]
    assert simulation.rewards == [0., 1., 1.]
    assert simulation.last_state == ("right", 0)
    expected = {("left", 0): .25, ("right", 0): .75} if noisy else {("right", 0): 1.}
    assert simulation.belief() == pytest.approx(expected)
    assert horizon.state("room")[0] == 3
    if noisy:
        misleading = AdaptivePlanner(
            Horizon([0, 1, 2], lambda depth: .02 * depth, rate=1., settle=1, check=4).prepare(("room",)),
            model, reflex="right",
        ).simulate(["room"] * 3, dict.fromkeys(pairs, .5), ("right", 0), draws=(.9, .1, .1))
        assert [misleading.decisions.action(i) for i in range(3)] == ["peek", "left", "left"]
        assert misleading.rewards == [0., -1., -1.]
        assert misleading.belief() == pytest.approx({("left", 0): .75, ("right", 0): .25})


def test_simulation_rolls_back_a_visit_when_a_later_belief_exhausts_the_budget() -> None:
    if native.load("adaptive") is None or native.load("branching") is None or native.load("horizon") is None:
        pytest.skip("requires the native adaptive planner")
    pairs = (("world", 0), ("world", 1))
    model = ContingentModel.stochastic(
        pairs, ("move",),
        lambda *_: [Transition(0, "same", 0., .5), Transition(1, "same", 0., .5)],
        dict.fromkeys(pairs, 0.),
    )
    horizon = Horizon([1], lambda _: 0.).prepare(("context",))
    adaptive = AdaptivePlanner(horizon, model, reflex="move")
    with pytest.raises(BudgetExceeded):
        adaptive.simulate(["context", "context"], {pairs[0]: 1.}, pairs[0], draws=(.25, .75), budget=2)
    assert horizon.state("context") == (0, {})
    completed = adaptive.simulate(["context", "context"], {pairs[0]: 1.}, pairs[0],
                                  draws=(.25, .75), budget=4)
    assert completed.decisions.steps == [2, 4]
    assert completed.last_state == pairs[1]
    assert completed.belief() == {pairs[0]: .5, pairs[1]: .5}
