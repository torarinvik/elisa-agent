"""Beliefs kept as bytes: by Elisa programs without Python, and by the Python classes that hold the same values."""
from __future__ import annotations

import math
import os
import pickle
import subprocess
from copy import deepcopy
from pathlib import Path
from typing import Any

import pytest

from nca.evidence.causes import StructureBatch, Structures
from nca.evidence.explanations import OPEN, Explanations
from nca.planner.foretelling import ForecastBatch, Foretelling


@pytest.mark.parametrize("level", ["-O0", "-O2"])
@pytest.mark.parametrize("name", ["alternative_answers", "causal_models", "causal_structures", "competing_explanations", "foretelling",
                                  "sealed_forecasts"])
def test_a_program_goes_on_from_the_beliefs_it_kept(tmp_path: Path, name: str, level: str) -> None:
    compiler, learn = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_LEARN_SOURCES")
    if not compiler or not learn:
        pytest.skip("set ELISA_STAGE1 and ELISA_LEARN_SOURCES to build the program")
    source, program = Path(__file__).with_name(name + ".elisa"), tmp_path / name
    subprocess.run([compiler, level, "-Wnever-leak=strict", "-I", learn, "-emit", "exe", "-o", program, source],
                   check=True, timeout=120)
    assert subprocess.run([program], check=False, timeout=30).returncode == 0


class Coin:
    """Says how likely heads are."""

    def __init__(self, heads: float) -> None:
        self.heads = heads

    def predict(self, action: object = None, dt: float = 1.0) -> None:
        pass

    def correct(self, observation: object) -> float:
        return 0.0 if observation is None else math.log(self.heads if observation else 1.0 - self.heads)


def sunny(action: object) -> dict[str, float]:
    return {"sun": 0.8, "rain": 0.2}


def rainy(action: object) -> dict[str, float]:
    return {"sun": 0.1, "rain": 0.9}


def copies(kept: Any) -> list[Any]:
    return [pickle.loads(pickle.dumps(kept, protocol)) for protocol in range(6)] + [deepcopy(kept)]


def damaged(kept: Any, name: str) -> None:
    state = kept.__getstate__()
    for image in (b"", state[name][:-1], state[name][:30] + bytes([state[name][30] ^ 1]) + state[name][31:]):
        with pytest.raises(ValueError, match="damaged"):
            type(kept).__new__(type(kept)).__setstate__(state | {name: image})


def test_explanations_go_on_after_a_pickle() -> None:
    beliefs = Explanations({"fair": Coin(0.5), "bent": Coin(0.9)}, open=math.log(0.4), share=0.05, room=2)
    for heads in (True, True, True, False):
        beliefs.predict()
        beliefs.observe(heads)
    beliefs.propose("late", Coin(0.7))
    for again in copies(beliefs):
        assert OPEN in again.weights() and list(again.named) == list(beliefs.named)
        for kept in (again, original := deepcopy(beliefs)):
            for heads in (True, False, True):
                kept.predict()
                kept.observe(heads)
        assert again.log_weights() == original.log_weights() and again.revisions == original.revisions
        assert (again.observed, again.surprise, again.room) == (original.observed, original.surprise, 2)
    damaged(beliefs, "_weighed")


def test_forecasts_go_on_after_a_pickle() -> None:
    batch = Foretelling({"sunny": sunny, "rainy": rainy}, open=math.log(0.5), share=0.1).prepare(["wait"], ["sun", "rain"])
    batch.score([("wait", "sun"), ("wait", None)])
    assert isinstance(batch, ForecastBatch)
    for again in copies(batch):
        original = deepcopy(batch)
        assert again.score([("wait", "rain")]) == original.score([("wait", "rain")])
        assert again.weights() == original.weights() and OPEN in again.weights()
    damaged(batch, "_kept")


@pytest.mark.parametrize("generated", [False, True])
def test_structures_go_on_after_a_pickle(generated: bool) -> None:
    domains = {"x": ("no", "yes"), "y": (0, 1, 2)}
    batch = (StructureBatch.generate(domains, 1) if generated else
             Structures(domains, [{"x": (), "y": ("x",)}, {"x": ("y",), "y": ()}], prior=[1.0, 2.0]).prepare())
    batch.learn([({"x": "yes", "y": 2}, ()), ({"x": "no", "y": 0}, ("x",))])
    more = [({"x": "yes", "y": 1}, ("y",)), ({"x": "yes", "y": 2}, ("x",))]
    for again in copies(batch):
        original = deepcopy(batch)
        assert again.weights() == original.weights() and again.candidate_count == original.candidate_count
        assert again.learn(more) == original.learn(more)
        assert again.information([{}, {"x": "no"}]) == original.information([{}, {"x": "no"}])
    damaged(batch, "_learner")
