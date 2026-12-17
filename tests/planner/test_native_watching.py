"""Exercise an independently compiled goal model through the public planner."""

import importlib.util
import os
import subprocess
import sys
import sysconfig
from array import array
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
