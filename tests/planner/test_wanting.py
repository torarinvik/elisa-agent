"""What others want, from what they do (THEORY §92)."""

from __future__ import annotations

from array import array
from collections.abc import Iterator, Mapping
from math import exp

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


def test_watching_centers_large_values_before_scaling() -> None:
    watching = Watching({0: 1.0, 4: 3.0}, MOVES, line, lambda _goal, _state: 1e308, sureness=4.0)
    assert watching.chances(0, 2, 1) == pytest.approx(dict.fromkeys(MOVES, 1 / 3))
    watching.seen(2, "left", 1)
    assert watching.weights() == pytest.approx({0: 0.25, 4: 0.75})


@pytest.mark.parametrize("sureness", [0.0, 1e-308])
def test_watching_scales_opposite_extreme_values(sureness: float) -> None:
    def value(_goal: int, place: int) -> float:
        return 1e308 if place == 3 else -1e308

    watching = Watching({4: 1.0}, ("left", "right"), line, value, sureness=sureness)
    expected = 1 / (1 + exp(-2 * (1e308 * sureness)))
    assert watching.chances(4, 2, 1)["right"] == pytest.approx(expected)


@pytest.mark.parametrize("along", [False, True])
@pytest.mark.parametrize("events", [
    [(2, "left", 4), (4, "right", 1), (3, "stay", 2), (1, "right", 4)] * 50,
    # One state with distinct moves, interrupted by another state and horizon.
    [(2, "left", 4), (2, "right", 4), (1, "stay", 4), (2, "left", 1), (2, "stay", 4)],
])
def test_installed_goal_inference_matches_sequential_predictions(
    along: bool, events: list[tuple[int, str, int]]
) -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")

    def transition(state: int, action: str) -> dict[int, float]:
        next_state = (state + STEP[action]) % 5
        return {next_state: .75, (next_state + 1) % 5: .25}

    watching = Watching({0: 2., 1: 0., 3: 1.}, MOVES, transition, reached, sureness=3., along=along)
    alternate = [(state, "stay", left) for state, _, left in events]
    batch = watching.prepare(events)
    for observations, posterior in ((events, batch.posterior()), (alternate, batch.posterior(alternate))):
        watching.afresh()
        for event in observations:
            watching.seen(*event)
        assert posterior == pytest.approx(watching.weights(), rel=1e-12, abs=1e-50)
        assert posterior[1] == 0.
    assert batch.posterior([]) == pytest.approx({0: 2/3, 1: 0., 3: 1/3})
    assert watching.prepare([]).posterior() == batch.posterior([])
    with pytest.raises(ValueError, match="invalid goal inference"):
        batch.posterior([(2, "left", 0)])
    # The buffer form writes the same weights in the goals' order, from labeled or encoded events alike.
    weights = array("d", [0.0, 0.0, 0.0])
    batch.posterior_into(weights, batch.encode(alternate))
    assert list(weights) == list(batch.posterior(alternate).values())
    batch.posterior_into(weights)
    assert list(weights) == list(batch.posterior().values())
    with pytest.raises(ValueError, match="invalid goal inference"):
        batch.posterior_into(array("d", [0.0]))


def test_sparse_goal_support_keeps_original_columns_and_order() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    goals = {goal: float(goal) if goal in (1, 4, 9) else 0. for goal in range(12)}
    events = [(2, "left", 2), (1, "stay", 1), (3, "right", 3)]
    watcher = Watching(goals, MOVES, line, reached, sureness=1.5, along=True)
    batch = watcher.prepare(events)
    for state, action, horizon in events:
        watcher.seen(state, action, horizon)
    expected = watcher.weights()
    output = array("d", [7.]) * len(goals)
    batch.posterior_into(output)
    assert list(output) == pytest.approx(list(expected.values()), rel=1e-12, abs=1e-15)
    assert all(output[index] == 0. for index, prior in goals.items() if not prior)
    assert batch.posterior([]) == pytest.approx({key: prior / 14 for key, prior in goals.items()})


def test_nested_goal_observations_keep_independent_encodings() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    events = [(2, "left", 2), (2, "stay", 1)]
    other = [(2, "right", 2), (2, "right", 1)]
    batch = Watching({1: 1., 3: 1.}, MOVES, line, reached, sureness=1.).prepare(events)
    encoded = batch.encode(events)
    expected = batch.posterior(events)
    nested = batch.posterior(other)
    assert expected != nested

    class ReentrantLabel(str):
        def __hash__(self) -> int:
            assert batch.posterior(other) == nested
            return super().__hash__()

    assert batch.posterior([events[0], (2, ReentrantLabel("stay"), 1)]) == expected
    with pytest.raises(KeyError):
        batch.posterior([other[0], (2, "missing", 1)])
    assert batch.posterior(events[:1]) == batch.posterior(batch.encode(events[:1]))
    assert batch.posterior(encoded) == batch.posterior() == batch.posterior(events) == expected


def test_posterior_borrows_packed_observation_slices() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    events = [(2, "left", 2), (2, "stay", 1)]
    other = [(2, "right", 2), (2, "right", 1)]
    batch = Watching({1: 1., 3: 1.}, MOVES, line, reached, sureness=1.).prepare(events)
    first, second = batch.encode(events), batch.encode(other)
    storage = array("q", [-1, *first, *second, -1])
    packed = memoryview(storage).toreadonly()
    assert batch.posterior(packed[1:1 + len(first)]) == batch.posterior(events)
    assert batch.posterior(packed[1 + len(first):-1]) == batch.posterior(other)
    for invalid in (packed[::2], packed.cast("B"), packed.cast("B").cast("q", (2, 5))):
        weights = array("d", [-1., -1.])
        with pytest.raises(TypeError, match="signed 64-bit vector"):
            batch.posterior_into(weights, invalid)
        assert list(weights) == [-1., -1.]


def test_observation_labels_can_release_the_input_during_encoding() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    events = [(2, "left", 2), (2, "stay", 1)]
    batch = Watching({1: 1., 3: 1.}, MOVES, line, reached, sureness=1.).prepare(events)
    expected = batch.encode(events)

    class ReleasingLabel(str):
        def __hash__(self) -> int:
            events.clear()
            return super().__hash__()

    events[0] = (2, ReleasingLabel("left"), 2)
    assert batch.encode(events) == expected
    assert not events


def test_goal_valuation_pins_both_label_sequences_through_callbacks() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")
    states = [1, 2]
    goals = [10, 20, 30]
    output = array("d", [9.]) * 6
    calls = []

    def value(goal: int, state: int) -> float:
        states.clear()
        goals.clear()
        calls.append((goal, state))
        return float(goal + state)

    assert kernel.goal_values(states, goals, {1}, array("d", [1., 0., 1.]), value, output)
    assert calls == [(10, 1), (30, 1)]
    assert output.tolist() == [11., 0., 31., 0., 0., 0.]


def test_observation_encoding_preserves_label_errors_and_integer_limits() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")

    batch = Watching({1: 1.}, MOVES, line, reached, sureness=1.).prepare([(2, "stay", 2)])
    for event, missing in [((99, "stay", 2), 99), ((2, "unknown", 2), "unknown")]:
        with pytest.raises(KeyError) as error:
            batch.encode([event])
        assert error.value.args == (missing,)
    with pytest.raises(OverflowError):
        batch.encode([(2, "stay", 1 << 63)])
    assert batch.encode([(2, "stay", -1)])[1] == -1

    class FailedLabel(str):
        def __hash__(self) -> int:
            raise RuntimeError("label failure")

    with pytest.raises(RuntimeError, match="label failure"):
        batch.encode([(2, FailedLabel("stay"), 2)])
    assert batch.encode([(2, "stay", 2)]) == array("q", [0, 2])


def test_integer_label_stream_tracks_changing_evidence_and_preserves_output_on_failure() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    low, high = -(1 << 63), (1 << 63) - 1
    watcher = Watching({low: 2., high: 1.}, (11, -7),
                       lambda state, action: {low if action == 11 else high: 1.},
                       lambda goal, state: float(goal == state), sureness=.75)
    events = [(high, 11, 3), (low, -7, 1), (high, -7, 2)]
    batch = watcher.prepare(events)
    weights = array("d", [0., 0.])
    for stream in (events, events[::-1], [], events[1:]):
        storage = array("q", [99, *(v for event in stream for v in event)])
        batch.posterior_labels_into(weights, memoryview(storage)[1:].toreadonly())
        assert weights.tolist() == list(batch.posterior(stream).values())
    for invalid in ([low, 11], [0, 11, 1], [high, 0, 1], [low, -7, 0]):
        previous = weights[:]
        with pytest.raises(ValueError, match="invalid labeled"):
            batch.posterior_labels_into(weights, array("q", invalid))
        assert weights == previous
    with pytest.raises(ValueError, match="invalid labeled"):
        batch.posterior_labels_into(array("d", [1.]), array("q"))
    text: Watching[int, int, str] = Watching({1: 1.}, ("stay",), lambda state, _: {state: 1.},
                    lambda goal, state: 1., sureness=1.)
    with pytest.raises(TypeError, match="integer states and actions"):
        text.prepare([(0, "stay", 1)]).posterior_labels_into(weights, array("q"))


def test_native_label_tables_require_unique_rows_and_columns() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")
    output = array("d", [7.])
    for states, actions in [([1, 1], [3, 4]), ([1, 2], [3, 3]), ([1], [3, 4]), ([1, 2], [])]:
        with pytest.raises(kernel.PlanningError):
            kernel.infer_labeled_goals_into(
                array("q", states), array("q", actions), array("q", [1, 2, 3, 4]),
                array("q", [0, 1, 0, 1]), array("d", [1.] * 4), array("d", [1., 0.]),
                array("q", [1, 3, 1]), array("d", [1.]), 1., False, output)
        assert output[0] == 7.


def test_observation_buffer_rejects_incomplete_and_extra_records() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    output = array("q", [0, 0])
    event = (2, "stay", 1)
    for records in ([], [event, event], [(2, "stay")], [(*event, 3)]):
        assert not kernel.encode_observations(records, {2: 0}, {"stay": 1}, 2, output)
    assert not kernel.encode_observations([event], {2: 0}, {"stay": 1}, 2, array("q", [0]))
    assert not kernel.encode_observations([event], {2: (1 << 63) - 1}, {"stay": 1}, 2, output)
    assert kernel.encode_observations([event], {2: 0}, {"stay": 1}, 2, output)
    assert output == array("q", [1, 1])
    for row, column, width in [(1, 0, 0), (1, 2, 2), (1 << 62, 0, 2), ((1 << 63) // 3, 2, 3)]:
        assert not kernel.encode_observations([event], {2: row}, {"stay": column}, width, output)
    assert kernel.encode_observations([event], {2: (1 << 62) - 1}, {"stay": 1}, 2, output)
    assert output[0] == (1 << 63) - 1


def test_transition_discovery_numbers_shared_successors_once_and_keeps_zero_mass() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    def move(state: int, action: str) -> dict[int, float]:
        return {state: .25, 3: .75, 2: 0.}

    ids: dict[int, int] = {}
    reached: set[int] = set()
    rows: list[tuple[list[int], list[int], list[float]]] = []

    def publish(ends: memoryview, targets: memoryview, chances: memoryview) -> bool:
        rows.append((ends.tolist(), targets.tolist(), list(map(float, chances))))
        return True

    assert kernel.discover_transitions(([0, 1],), array("q"), ("move",), move, ids, reached, publish)
    assert rows == [([3, 6], [0, 2, 3, 1, 2, 3], [.25, .75, 0.] * 2)]
    assert ids == {0: 0, 1: 1, 3: 2, 2: 3}
    assert reached == set(ids)


def test_sparse_transition_discovery_skips_closed_depths_and_stops_at_zero() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")
    calls: list[int] = []

    def move(state: int, action: str) -> dict[int, float]:
        calls.append(state)
        return {min(state + 1, 4): 1.}

    watcher = Watching({1: 1.}, ["move"], move, reached, sureness=1.)
    batch = watcher.prepare([(0, "move", 1), (3, "move", 10**9)])
    assert calls == [3, 4, 0]
    assert batch._ids == {3: 0, 4: 1, 0: 2, 1: 3}
    assert list(batch._ends) == [1, 2, 3, 3]


def test_goal_valuation_skips_unreached_and_disabled_pairs_and_stops_on_error() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    calls: list[tuple[int, int]] = []

    def value(goal: int, state: int) -> float:
        calls.append((goal, state))
        if goal == 3:
            raise LookupError("valuation failed")
        return float(goal == state)

    watching = Watching({0: 0., 1: 1., 3: 1., 4: 1.}, ["right"], line, value, sureness=1.)
    with pytest.raises(LookupError, match="valuation failed"):
        watching.prepare([(1, "right", 2)])
    assert calls == [(1, 2), (3, 2)]


def test_observation_rows_stop_at_first_extra_field_and_propagate_errors() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    def oversized() -> Iterator[int]:
        yield from (1, 2, 3, 4)
        pytest.fail("read past the first extra observation field")

    def broken() -> Iterator[int]:
        yield from (1, 2, 3)
        raise LookupError("row failed")

    class Reordered(tuple[int, int, int]):
        def __iter__(self) -> Iterator[int]:
            yield from reversed(self)

    output = array("q", [-1, -1])
    assert not kernel.group_observations([oversized()], 1, {})
    assert not kernel.encode_observations([oversized()], {1: 0}, {2: 0}, 1, output)
    with pytest.raises(LookupError, match="row failed"):
        kernel.group_observations([broken()], 1, {})
    with pytest.raises(LookupError, match="row failed"):
        kernel.encode_observations([broken()], {1: 0}, {2: 0}, 1, output)
    assert output.tolist() == [-1, -1]
    assert kernel.encode_observations([Reordered((3, 2, 1))], {1: 0}, {2: 0}, 1, output)
    assert output.tolist() == [0, 3]


def test_observation_grouping_preserves_order_and_checks_depth_before_discovery() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    layers: dict[int, list[int]] = {}
    events = [(3, "stay", 1 << 40), (2, "left", 1), (3, "right", 1), (2, "stay", 1)]
    assert kernel.group_observations(events, len(events), layers)
    assert layers == {1 << 40: [3], 1: [2, 3, 2]}
    assert not kernel.group_observations(events, len(events), layers)
    assert not kernel.group_observations(events, len(events) - 1, {})
    assert not kernel.group_observations(events, len(events) + 1, {})
    assert not kernel.group_observations([(2, "left")], 1, {})

    def unexpected(state: int, action: str) -> dict[int, float]:
        raise AssertionError("invalid observations must fail before model discovery")

    watching = Watching({1: 1.}, MOVES, unexpected, reached, sureness=1.)
    with pytest.raises(ValueError, match="at least one step"):
        watching.prepare([(2, "stay", 1), (1, "left", 0)])
    with pytest.raises(OverflowError):
        watching.prepare([(2, "stay", 1 << 63)])


@pytest.mark.parametrize("during", ["discovery", "valuation"])
def test_prepared_posterior_uses_the_moves_that_discovered_the_graph(during: str) -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")

    events = [(3, "right", 1)]
    reference = Watching({0: 1., 4: 1.}, MOVES, line, reached, sureness=3.)
    reference.seen(*events[0])

    def transition(state: int, action: str) -> Mapping[int, float]:
        if during == "discovery":
            events.clear()
        return line(state, action)

    def value(goal: int, state: int) -> float:
        if during == "valuation":
            events.clear()
        return reached(goal, state)

    batch = Watching({0: 1., 4: 1.}, MOVES, transition, value, sureness=3.).prepare(events)
    assert not events
    assert batch.posterior() == pytest.approx(reference.weights())


def test_sparse_discovery_retains_roots_across_callbacks_and_propagates_errors() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")
    events = [(4, "move", 1), (7, "move", 1 << 40), (2, "move", 1)]
    calls: list[int] = []
    published: list[list[int]] = []

    def publish(ends: memoryview, targets: memoryview, chances: memoryview) -> bool:
        published.append(ends.tolist())
        return True

    def move(state: int, action: str) -> dict[int, float]:
        events.clear()
        calls.append(state)
        return {state: 1.}

    def fail(state: int, action: str) -> dict[int, float]:
        raise LookupError("missing transition")

    with pytest.raises(LookupError, match="missing transition"):
        kernel.discover_observations(events, 3, ("move",), fail, {}, set(), publish)
    assert not published
    assert kernel.discover_observations(events, 3, ("move",), move, {}, set(), publish)
    assert calls == [7, 4, 2]
    assert published == [[1, 2, 3]]


def test_sparse_observation_depths_resume_discovery_without_expanding_terminal_states() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")

    visits: list[int] = []

    def transition(state: int, action: str) -> dict[int, float]:
        visits.append(state)
        return {min(state + 1, 2) if state < 3 else state + 1: 1.}

    watching = Watching({1: 1.}, ["right"], transition, reached, sureness=1.)
    batch = watching.prepare([(5, "right", 1), (0, "right", 100_000),
                              (3, "right", 2), (1, "right", 99_999)])
    # At depth one the pending successor precedes the newly observed state.
    # States reached only at depth zero get empty rows and no callbacks.
    assert visits == [0, 1, 2, 3, 4, 5]
    assert batch.encode([(5, "right", 1)]) == array("q", [5, 1])
    assert batch.posterior([(3, "right", 2)]) == {1: 1.}


def test_installed_goal_inference_retains_rare_evidence_and_supports_deep_queries() -> None:
    from nca import native

    if native.load("planning") is None:
        pytest.skip("requires the native planning extension")
    # Each observation has finite log likelihood, but two uncentered
    # additions would put both supported goals at negative infinity.
    rare = Watching({0: 1., 4: 1.}, MOVES, line, lambda _, state: 1e308 if state == 3 else 0., sureness=1.)
    assert rare.prepare([(2, "left", 1)] * 3).posterior() == {0: .5, 4: .5}
    watching = Watching({0: 1., 4: 1.}, MOVES, line, reached, sureness=1000.)
    events = [(1, "right", 1), (3, "left", 1)]
    assert watching.prepare(events).posterior() == pytest.approx({0: .5, 4: .5})
    assert watching.prepare([(2, "stay", 5000)]).posterior() == pytest.approx({0: .5, 4: .5})


@pytest.mark.parametrize("seed", [3, 17, 49])
def test_native_stochastic_suffixes_match_reference(seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    from random import Random

    random = Random(seed)
    probabilities = {(s, a): random.random() for s in range(5) for a in range(3)}
    features = [[random.uniform(-2., 2.) for _ in range(4)] for _ in range(5)]

    def model(state: int, action: int) -> dict[int, float]:
        p = probabilities[state, action]
        return {(state + action) % 5: p, (state + action + 1) % 5: 1. - p}

    learner = MaximumEntropy((0, 1, 2), model, features.__getitem__, spread=1.7)
    if learner.backend != "elisa":
        pytest.skip("requires the native planning extension")
    weights = [random.uniform(-1., 1.) for _ in range(4)]
    paths = [([random.randrange(5) for _ in range(n + 1)], [random.randrange(3) for _ in range(n)])
             for n in (0, 1, 3, 6, 2, 6)]
    paths.append(paths[-1])
    batch = learner.prepare(paths)
    likelihood, gradient = batch.evaluate(weights)
    learned = batch.fit(rate=.007, rounds=13)
    replacement = [([3, 1, 2, 3], [0, 2, 1]), ([1], []), ([0, 3], [1])]
    changed = batch.fit(replacement, rate=.01, rounds=7)
    assert batch.fit(rate=.007, rounds=13) == learned
    expected = learner.expected_features(weights, 4, 6)
    policy = learner.policy(weights)(4, 6)
    monkeypatch.setenv("NCA_NATIVE", "0")
    assert learner.backend == "python"
    assert likelihood == pytest.approx(learner.likelihood(weights, paths), abs=1e-12)
    assert gradient == pytest.approx(learner.gradient(weights, paths), abs=1e-12)
    assert learned == pytest.approx(learner.fit(paths, rate=.007, rounds=13), abs=1e-12)
    assert changed == pytest.approx(learner.fit(replacement, rate=.01, rounds=7), abs=1e-12)
    assert expected == pytest.approx(learner.expected_features(weights, 4, 6), abs=1e-12)
    assert policy == pytest.approx(learner.policy(weights)(4, 6), abs=1e-12)


def test_inverse_features_only_collect_reached_rows_and_stop_at_first_error() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")
    states = (3, 2, 1)
    output = array("d", [7.]) * 6
    calls: list[int] = []

    def features(state: int) -> list[float]:
        calls.append(state)
        return [-1., float(state)]

    assert not kernel.inverse_features(states, {2, 1}, features, 3, output)
    assert not calls
    assert kernel.inverse_features(states, {2, 1}, features, 2, output)
    assert calls == [2, 1]
    assert list(output) == [0., 0., -1., 2., -1., 1.]
    assert not kernel.inverse_features(states, {2}, lambda _: [0.], 2, output)

    def fail(state: int) -> list[float]:
        calls.append(state)
        raise LookupError("missing feature")

    calls.clear()
    with pytest.raises(LookupError, match="missing feature"):
        kernel.inverse_features(states, {2, 1}, fail, 2, output)
    assert calls == [2]


def test_inverse_features_check_both_sequence_lengths_and_iteration() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    class Misreported(list[int]):
        def __len__(self) -> int:
            return 1

    output = array("d", [0.])
    for sequence in (Misreported(), Misreported([1, 2])):
        assert not kernel.inverse_features(sequence, {1}, lambda _: [1.], 1, output)
        assert not kernel.inverse_features((1,), {1}, lambda _: sequence, 1, output)
    assert kernel.inverse_features({}, set(), lambda _: [], 0, array("d"))
    assert not kernel.inverse_features({}, set(), lambda _: [], 0, output)


def test_planner_snapshots_bound_custom_rows_before_conversion() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    class Oversized:
        def __len__(self) -> int:
            return 2

        def __iter__(self) -> Iterator[int]:
            yield from (0, 1, 2)
            pytest.fail("read past the first excess field")

    class Edges:
        def items(self) -> list[Oversized]:
            return [Oversized()]

    output = array("d", [-1., -1.])
    assert not kernel.inverse_features((0,), {0}, lambda _: Oversized(), 2, output)
    assert output.tolist() == [-1., -1.]
    assert kernel.measure_paths([Oversized()], array("q", [0])) < 0
    assert not kernel.fixed_transitions((0,), (0,), lambda *_: Edges(), {0: 0}, 0,
                                        lambda *_: pytest.fail("published an invalid transition"))

    def broken() -> Iterator[int]:
        yield from (0, 1)
        raise LookupError("broken pair")

    with pytest.raises(LookupError, match="broken pair"):
        kernel.measure_paths([broken()], array("q", [0]))


def test_inverse_features_hold_items_across_numeric_conversion() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    class ChangeRow:
        def __float__(self) -> float:
            row.clear()
            return 2.

    row = [ChangeRow(), 3.]
    output = array("d", [0., 0.])
    assert kernel.inverse_features((0,), {0}, lambda _: row, 2, output)
    assert not row
    assert list(output) == [2., 3.]
    with pytest.raises(TypeError):
        kernel.inverse_features((0,), {0}, lambda _: [object(), 1.], 2, output)


def test_installed_fit_is_isolated_and_queries_only_reachable_rows() -> None:
    calls: list[tuple[int, str]] = []

    def advance(state: int, action: str) -> dict[int, float]:
        assert state < 3
        calls.append((state, action))
        return {state + 1: 1.}

    features = [[float(i)] for i in range(4)]
    learner = MaximumEntropy(("x", "y"), advance, features.__getitem__, spread=2.)
    if learner.backend != "elisa":
        pytest.skip("requires the native planning extension")
    states = [0, 1, 2, 3]
    moves = ["x", "y", "x"]
    batch = learner.prepare([(states, moves)])
    assert len(calls) == 6
    features[2][0] = float("nan")
    moves.clear()
    assert batch.fit(rounds=20) == [0.]
    assert batch.evaluate([2.])[1] == pytest.approx([-.5])
    assert len(calls) == 6
    with pytest.raises(ValueError, match="invalid inverse"):
        batch.fit([([2, 3, 4], ["x", "y"])])
    with pytest.raises(ValueError, match="weight vector"):
        batch.evaluate([1., 2.])


def test_inverse_installation_groups_roots_by_depth_and_skips_terminal_states() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    paths = [([1, 2, 3], ["a", "a"]), ([4], []),
             ([5, 6, 7, 8], ["a"] * 3), ([9, 10], ["a"])]
    layers: list[list[int]] = []
    ends = array("q", [0]) * len(paths)
    assert kernel.install_paths(paths, layers, ends) == 6
    assert layers == [[2, 7, 9], [1, 6], [5]]
    assert ends == array("q", [2, 2, 5, 6])
    assert kernel.install_paths(paths, layers, ends) < 0
    assert kernel.install_paths(paths, [], array("q", [0])) < 0
    assert kernel.install_paths([([0], ["a"])], [], array("q", [0])) < 0


def test_inverse_installation_rechecks_path_lengths_after_callbacks() -> None:
    paths = [([0, 1], ["a"]), ([1, 2], ["a"])]

    def transition(state: int, action: str) -> dict[int, float]:
        paths[:] = [([0], []), ([1, 1, 2], ["a", "a"])]
        return {state: 1.}

    learner: MaximumEntropy[int, str] = MaximumEntropy(("a",), transition, lambda _: [1.], spread=1.)
    if learner.backend != "elisa":
        pytest.skip("requires the native planning extension")
    with pytest.raises(ValueError, match="path lengths changed"):
        learner.prepare(paths)


def test_inverse_path_encoding_keeps_later_paths_alive_during_label_lookup() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    class ReleasingLabel(str):
        def __hash__(self) -> int:
            paths.clear()
            return super().__hash__()

    paths = [([2, 1], [ReleasingLabel("left")]), ([1, 0], ["left"])]
    ends = array("q", [0, 0])
    choices = array("q", [0, 0])
    assert kernel.measure_paths(paths, ends) == 2
    assert kernel.encode_paths(paths, {2: 2, 1: 1}, {"left": 1}, 3, choices, ends)
    assert not paths
    assert choices == array("q", [7, 4])
    assert not kernel.encode_paths(paths, {}, {}, 3, choices, ends)


def test_inverse_path_handlers_validate_each_boundary_and_preserve_lookup_errors() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")

    paths = [([2], []), ([2, 1, 0], ["left", "left"])]
    ends = array("q", [0, 0])
    choices = array("q", [0, 0])
    ids, columns = {2: 2, 1: 1}, {"left": 1}
    assert kernel.measure_paths(paths, ends) == 2
    assert ends == array("q", [0, 2])
    assert kernel.encode_paths(paths, ids, columns, 3, choices, ends)
    assert choices == array("q", [7, 4])
    # Even an early column is invalid if the complete action row cannot fit.
    partial = {2: (1 << 63) // 3, 1: 1}
    assert not kernel.encode_paths(paths, partial, columns, 3, choices, ends)
    assert not kernel.encode_paths(paths, ids, columns, 0, choices, ends)
    assert not kernel.encode_paths(paths, ids, {"left": 3}, 3, choices, ends)
    # The total still fits, but the observations now belong to different paths.
    changed = [([2, 1], ["left"]), ([1, 0], ["left"])]
    assert not kernel.encode_paths(changed, ids, columns, 3, choices, ends)
    assert not kernel.encode_paths(paths, ids, columns, 3, array("q", [0]), ends)
    assert kernel.measure_paths(paths, array("q", [0])) < 0
    assert kernel.measure_paths([([2], ["left"])], array("q", [0])) < 0
    for rows, actions, missing in [({}, columns, 2), (ids, {}, "left")]:
        with pytest.raises(KeyError) as error:
            kernel.encode_paths(paths, rows, actions, 3, choices, ends)
        assert error.value.args == (missing,)


def test_empty_evidence_and_deep_native_horizons() -> None:
    learner: MaximumEntropy[int, int] = MaximumEntropy((0,), lambda state, _: {state: 1.}, lambda _: [1.], spread=2.)
    assert learner.likelihood([3.], []) == 0.
    assert learner.gradient([3.], []) == [-.75]
    assert learner.fit([([0], [])]) == [0.]
    if learner.backend == "elisa":
        assert learner.expected_features([.5], 0, 5000) == [5000.]
        assert learner.policy([.5])(0, 5000) == {0: 1.}


def test_native_inverse_rejects_invalid_shapes_mass_and_missing_transitions() -> None:
    from nca import native

    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires the native planning extension")
    for actions in (0, -1):
        with pytest.raises(kernel.PlanningError):
            kernel.inverse(actions, [1], [0], [1.], [0.], [0], [1], -1, [0.], 1., .1, 1)
    for ends, targets, chances, observed, limits in [
        ([1], [1], [1.], [0], [1]),
        ([2], [0], [1.], [0], [1]),
        ([1], [0], [float("nan")], [0], [1]),
        ([1], [0], [.75], [0], [1]),
        ([1], [0], [1.], [-1], [1]),
        ([1], [0], [1.], [0], [2]),
        ([0], [], [], [0], [1]),
    ]:
        with pytest.raises(kernel.PlanningError):
            kernel.inverse(1, ends, targets, chances, [0.], observed, limits, -1, [0.], 1., .1, 1)
    for boundaries in ([], [2, 1], [-1, 1], [0]):
        with pytest.raises(kernel.PlanningError):
            kernel.inverse_paths(1, [1], [0], [1.], [0.], [0], boundaries, [0.], 1., .1, 1)
