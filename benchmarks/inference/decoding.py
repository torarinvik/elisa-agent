"""Decode many arity sequences in one native call (THEORY §21).

Run with ``benchmarks/episode_cpu.py inference.decoding:batched --kernel decoding`` and
``PYTHONPATH`` naming the ``benchmarks`` folder. A run decodes 200 sequences of 24 rows
over the alphabet (0, 1, 2) with ``decode_many``, reusing the previous run's arrays; the check compares the latest run with
``decode`` applied to each sequence alone, computed once at setup.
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
    selected = 0.0

    def run() -> int:
        nonlocal selected
        selected = Rung._fit(observations, targets, entries)
        return rows

    def check() -> None:
        if selected != expected:
            raise RuntimeError("calibration differs from the reference probability grid")

    return run, check
