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
