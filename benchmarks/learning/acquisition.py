"""Acquire a vector interface from examples by least squares (§36.19).

Run with ``benchmarks/episode_cpu.py learning.acquisition:vector_fit
--kernel episodes --entry least_squares`` and ``PYTHONPATH`` naming the
``benchmarks`` folder. ``vector_fit`` fits an affine map from 256 examples of
eight inputs to four outputs, as an acquisition step does from the cases it
kept: validating the examples, packing them, and fitting natively. Each run is
one fit, checked against the map the examples were made from.
"""

from __future__ import annotations

import random
from collections.abc import Callable

from nca.abi import Contract
from nca.learning.vector import fit_vector_affine

EXAMPLES, INPUTS, OUTPUTS = 256, 8, 4


def vector_fit() -> tuple[Callable[[], int], Callable[[], None]]:
    """Fit the same examples every run."""
    rng = random.Random(0)
    truth = [[rng.gauss(0.0, 1.0) for _ in range(OUTPUTS)] for _ in range(INPUTS + 1)]
    keys = [tuple(rng.gauss(0.0, 1.0) for _ in range(INPUTS)) for _ in range(EXAMPLES)]
    labels = [tuple(sum(key[i] * truth[i][o] for i in range(INPUTS)) + truth[INPUTS][o] for o in range(OUTPUTS))
              for key in keys]
    contract = Contract(("hypothetical-input",), "hypothetical-output")
    probe = keys[0]
    latest = [fit_vector_affine(contract, keys, labels, cost=1.0)]

    def run() -> int:
        latest[0] = fit_vector_affine(contract, keys, labels, cost=1.0)
        return EXAMPLES

    def check() -> None:
        if any(abs(found - wanted) > 1e-9 for found, wanted in zip(latest[0].invoke(probe), labels[0], strict=True)):
            raise RuntimeError("the fitted map misses the examples it was made from")

    return run, check
