"""Decode many arity sequences in one native call (THEORY §21).

Run with ``benchmarks/episode_cpu.py inference.decoding:batched --kernel decoding`` and
``PYTHONPATH`` naming the ``benchmarks`` folder. A run decodes 200 sequences of 24 rows
over the alphabet (0, 1, 2) with ``decode_many``, reusing the previous run's arrays; the check compares the latest run with
``decode`` applied to each sequence alone, computed once at setup.

The grouped prediction providers exercise public CPU decisions on 4096
rows of 32 scores and compare the eight groups with a NumPy reference.
"""

from __future__ import annotations

from collections.abc import Callable

import numpy as np

from nca.decoding import DecodedBatch, decode, decode_many

SEQUENCES, ROWS = 200, 24
Checked = tuple[Callable[[], int], Callable[[], None]]


def batched() -> Checked:
    """200 sequences of 24 rows a run."""
    rows = np.log(np.random.default_rng(0).dirichlet(np.ones(3), size=SEQUENCES * ROWS))
    ends = np.arange(ROWS, SEQUENCES * ROWS + 1, ROWS, dtype=np.int64)
    expected = [decode(rows[end - ROWS:end]) for end in ends]
    latest: list[DecodedBatch | None] = [None]

    def run() -> int:
        latest[0] = decode_many(rows, ends, into=latest[0])
        return SEQUENCES

    def check() -> None:
        batch = latest[0]
        assert batch is not None
        for index, alone in enumerate(expected):
            together = batch.decoded(index)
            if (alone is None) != (together is None) or (
                    alone is not None and together is not None and (
                        together.arities != alone.arities
                        or not np.isclose(together.log_z, alone.log_z, rtol=1e-12, atol=1e-12))):
                raise RuntimeError("batched decoding differs from decoding each sequence alone")

    return run, check


def calibration() -> Checked:
    """Fit a temperature to stored observations, including grouping and selection."""
    import torch

    from nca.ladder import Rung

    rng = np.random.default_rng(1220)
    rows, width, size = 512, 32, 4
    scores = rng.standard_normal((rows, width))
    entries = [tuple(range(i, i + size)) for i in range(0, width, size)]
    # Draw targets from a noisy version of the same observations.
    labels = (scores + rng.gumbel(size=scores.shape)).argmax(axis=1) // size
    temperatures = np.geomspace(0.1, 8.0, 120)

    def loss(temperature: float) -> float:
        weights = np.exp(scores / temperature)
        grouped = weights.reshape(rows, -1, size).sum(axis=2)
        return float(-np.log(grouped[np.arange(rows), labels] / weights.sum(axis=1)).mean())

    expected = min(temperatures, key=loss)
    observations = torch.from_numpy(scores)
    targets = torch.from_numpy(labels)
    # A held-out label is a class; any of its entry's will do.
    rung, selected = Rung(None), 0.0
    held_out = observations, targets * size

    def run() -> int:
        nonlocal selected
        rung.temperatures = {}
        rung.held_out = held_out
        selected = rung.temperature(entries)
        return rows

    def check() -> None:
        if selected != expected:
            raise RuntimeError("calibration differs from the reference probability grid")

    return run, check


def probabilities() -> Checked:
    return _grouped(logarithmic=False)


def log_probabilities() -> Checked:
    return _grouped(logarithmic=True)


def probabilities_f32() -> Checked:
    return _grouped(logarithmic=False, single=True)


def log_probabilities_f32() -> Checked:
    return _grouped(logarithmic=True, single=True)


def _grouped(*, logarithmic: bool, single: bool = False) -> Checked:
    """Include column selection, output allocation and the reading of a tensor."""
    import torch

    from nca.ladder import Rung

    rows, width, groups = 4096, 32, 8
    scores = np.random.default_rng(31).normal(size=(rows, width))
    if single:
        scores = scores.astype(np.float32).astype(np.float64)
    decision = tuple(tuple(range(i, width, groups)) for i in range(groups))
    logs = (np.logaddexp.reduce(scores.reshape(rows, -1, groups), axis=1)
            - np.logaddexp.reduce(scores, axis=1)[:, None])
    expected = logs if logarithmic else np.exp(logs)
    observations = torch.from_numpy(scores)
    if single:
        observations = observations.float()
        if not logarithmic:
            expected = expected.astype(np.float32)
    rung = Rung(None)
    predict = rung.log_distribution if logarithmic else rung.distribution
    latest: memoryview | None = None

    def run() -> int:
        nonlocal latest
        latest = predict(observations, decision)
        return rows

    def check() -> None:
        assert latest is not None
        np.testing.assert_allclose(np.asarray(latest), expected, rtol=1e-12, atol=1e-14)

    return run, check
