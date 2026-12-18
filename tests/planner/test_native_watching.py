"""Exercise an independently compiled goal model through the public planner."""

import importlib.util
import os
import subprocess
import sys
import sysconfig
from array import array
from collections.abc import Iterator
from pathlib import Path
from types import ModuleType

import pytest

from nca import native
from nca.planner.wanting import NativeWatching, Watching


@pytest.fixture(scope="module")
def model(tmp_path_factory: pytest.TempPathFactory) -> ModuleType:
    compiler = os.environ.get("ELISA_STAGE1")
    if not compiler:
        pytest.skip("set ELISA_STAGE1 to compile the model")
    source = Path(__file__).parents[2] / "benchmarks/goal_model.elisa"
    output = tmp_path_factory.mktemp("watching") / ("goal_model" + sysconfig.get_config_var("EXT_SUFFIX"))
    subprocess.run([compiler, *native.compile_flags(), "-emit", "pymodule-so", "-o", output, source],
                   check=True, timeout=60, env=dict(os.environ, PYTHON_BIN=sys.executable))
    spec = importlib.util.spec_from_file_location("goal_model", output)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.mark.parametrize("states", [None, range(30, -1, -1)])
@pytest.mark.parametrize("along", [False, True])
def test_native_model_matches_sequential_updates(model: ModuleType, states: range | None, along: bool) -> None:
    goals = {"first": 2., "inactive": 0., "last": 3.}
    positions = {key: index for index, key in enumerate(goals)}
    actions = (2, -3, 0)

    def transition(state: int, action: int) -> dict[int, float]:
        return {(state + action) % 31: .75, (state + action + 1) % 31: .25}

    def value(goal: str, state: int) -> float:
        distance = (positions[goal] - state) % 31
        return -min(distance, 31 - distance) / 10

    reference = Watching(goals, actions, transition, value, sureness=2., along=along)
    compiled = NativeWatching(goals, actions, model, states=states, sureness=2., along=along)
    for observations in ([(30, 2, 1), (1, -3, 4), (7, 0, 2)], [(0, -3, 3)], []):
        reference.afresh()
        for event in observations:
            reference.seen(*event)
        events = array("q", (item for event in observations for item in event))
        assert compiled.posterior(events) == pytest.approx(reference.weights(), abs=1e-12, rel=1e-12)


@pytest.mark.parametrize("states", [None, range(31)])
def test_failed_inference_preserves_output(model: ModuleType, states: range | None) -> None:
    watcher = NativeWatching({0: 1., 1: 1.}, [-1, 1], model, states=states, sureness=1.)
    for event in ([0, 2, 1], [0, 1, 0], [0, 1], [31, 1, 1]):
        weights = array("d", [7., 8.])
        with pytest.raises(ValueError, match="InvalidGraph"):
            watcher.posterior_into(weights, array("q", event))
        assert weights == array("d", [7., 8.])
    with pytest.raises(ValueError, match="InvalidWorkspace"):
        watcher.posterior_into(array("d", [0.]), array("q"))
    assert watcher.posterior(array("q")) == {0: .5, 1: .5}


def test_rejects_python_fallback_and_duplicate_labels(model: ModuleType) -> None:
    with pytest.raises(TypeError, match="reachable"):
        NativeWatching({0: 1.}, [1], ModuleType("unbound"), sureness=1.)
    with pytest.raises(ValueError, match="unique"):
        NativeWatching({0: 1.}, [1, 1], model, sureness=1.)
    with pytest.raises(ValueError, match="unique"):
        NativeWatching({0: 1.}, [1], model, states=[2, 2], sureness=1.)


@pytest.mark.parametrize("along", [False, True])
@pytest.mark.parametrize("sureness", [0., 2.5])
def test_batched_move_forecasts_match_filter(along: bool, sureness: float) -> None:
    if native.load("planning") is None:
        pytest.skip("requires native planning")
    actions = ("wait", "go")

    def transition(state: int, move: str) -> dict[int, float]:
        after = (state + (move == "go")) % 4
        return {after: .75, (after + 1) % 4: .25}

    def value(goal: int, state: int) -> float:
        assert goal != 2
        return float(state == goal)

    watcher = Watching({0: 1., 2: 0., 3: 2.}, actions, transition, value, sureness=sureness, along=along)
    events = [(1, "wait", 3), (0, "go", 1), (2, "go", 2)]
    model = watcher.prepare(events)
    queries = [(1, 3), (2, 2), (0, 1), (1, 3), (2, 1)]
    packed = model.encode_queries(queries)
    output = array("d", [-1.]) * (len(queries) * len(actions))
    weights = array("d", [0.]) * 3
    for observations in (events, events[1:], []):
        watcher.afresh()
        for event in observations:
            watcher.seen(*event)
        model.posterior_into(weights, observations)
        model.expected_into(output, packed, weights)
        reference = [p for query in queries for p in watcher.expected(*query).values()]
        assert output.tolist() == pytest.approx(reference, abs=1e-12)
    model.expected_into(array("d"), model.encode_queries([]), weights)


def test_posterior_and_forecast_share_a_numeric_journal() -> None:
    if native.load("planning") is None:
        pytest.skip("requires native planning")
    watcher = Watching({0: 1., 1: 2.}, [0, 1], lambda state, action: {state + action: 1.},
                       lambda goal, state: float(state == goal), sureness=1.)
    events = [(0, 0, 1)]
    model = watcher.prepare(events)
    packed = model.encode_queries([(0, 1)])
    expected = array("d", [0., 0.])
    reference = array("d", model.posterior(events).values())
    model.expected_into(expected, packed, reference)

    journal = array("d", [-1.] * 6)
    weights = memoryview(journal)[1:3]
    forecast = memoryview(journal)[3:5]
    queries = memoryview(array("q", [-1, *packed, -1]))[1:-1].toreadonly()
    model.posterior_into(weights)
    model.expected_into(forecast, queries, weights.toreadonly())
    assert journal.tolist() == [-1., *reference, *expected, -1.]

    for invalid in (forecast.toreadonly(), memoryview(journal)[1:5:2], forecast.cast("B")):
        with pytest.raises(TypeError, match="writable.*double"):
            model.expected_into(invalid, queries, weights)
        with pytest.raises(TypeError, match="writable.*double"):
            model.posterior_into(invalid)
    with pytest.raises(TypeError, match="signed 64-bit vector"):
        model.expected_into(forecast, queries.cast("B"), weights)
    for invalid in (weights.cast("B"), memoryview(journal)[1:5:2]):
        with pytest.raises(ValueError, match="one double per installed goal"):
            model.expected_into(forecast, queries, invalid)
    assert journal.tolist() == [-1., *reference, *expected, -1.]


def test_forecast_validates_support_and_preserves_destination() -> None:
    if native.load("planning") is None:
        pytest.skip("requires native planning")
    watcher = Watching({0: 1., 1: 0.}, [0, 1], lambda state, action: {state + action: 1.},
                       lambda goal, state: float(state == goal), sureness=1.)
    model = watcher.prepare([(0, 0, 1)])
    good = model.encode_queries([(0, 1)])
    weights = array("d", [1., 0.])
    output = array("d", [7., 8.])
    for invalid in ([0., 0.], [-1., 0.], [1., 1.], [float("nan"), 0.], [float("inf"), 0.], [1.]):
        with pytest.raises(ValueError):
            model.expected_into(output, good, array("d", invalid))
    for query in ([-1, 1], [0, 0], [0], [2**63 - 1, 1], [0, 2], [0, 2**63 - 1]):
        with pytest.raises(ValueError):
            model.expected_into(output, array("q", query), weights)
    with pytest.raises(ValueError):
        model.expected_into(output, model.encode_queries([(0, 1), (0, 1)]), weights)
    with pytest.raises(ValueError):
        model.encode_queries([(7, 1)])
    assert output.tolist() == [7., 8.]


def test_forecast_queries_pin_rows_and_preserve_iterator_errors() -> None:
    kernel = native.load("planning")
    if kernel is None:
        pytest.skip("requires native planning")
    watcher = Watching({0: 1.}, [0], lambda state, action: {state: 1.},
                       lambda goal, state: 1., sureness=1.)
    model = watcher.prepare([(0, 0, 2)])
    pairs = [(0, 2), (0, 1)]
    expected = model.encode_queries(iter(pairs))
    assert model.encode_queries(pairs) == model.encode_queries(tuple(pairs)) == expected

    class ReorderedPair(tuple[int, int]):
        def __iter__(self) -> Iterator[int]:
            yield self[1]
            yield self[0]

    assert model.encode_queries([ReorderedPair((2, 0)), (0, 1)]) == expected
    for malformed in ((), (0,), (0, 2, 3)):
        assert not kernel.encode_queries([malformed], {0: 0}, array("q", [0, 0]))

    class ClearingState(int):
        def __hash__(self) -> int:
            pairs.clear()
            return super().__hash__()

    pairs[0] = (ClearingState(0), 2)
    assert model.encode_queries(pairs) == expected
    assert not pairs

    class ClearingRow(int):
        def __hash__(self) -> int:
            row.clear()
            return super().__hash__()

    row = [ClearingRow(0), 2]
    output = array("q", [-1, -1])
    assert kernel.encode_queries([row], {0: 0}, output)
    assert not row
    assert output.tolist() == [0, 2]

    def broken() -> Iterator[int]:
        yield 0
        yield 1
        raise LookupError("query producer failed")

    def oversized() -> Iterator[int]:
        yield from (0, 1, 2)
        pytest.fail("advanced beyond the first extra field")

    with pytest.raises(LookupError, match="query producer failed"):
        kernel.encode_queries([broken()], {0: 0}, array("q", [0, 0]))
    assert not kernel.encode_queries([oversized()], {0: 0}, array("q", [0, 0]))
    with pytest.raises(OverflowError):
        model.encode_queries([(0, 2**63)])
    with pytest.raises(ValueError):
        model.encode_queries([(0, 0)])
    for size in (0, 1, 3, 4):
        output = array("q", [-1]) * size
        assert not kernel.encode_queries([(0, 1)], {0: 0}, output)
        assert output.tolist() == [-1] * size
