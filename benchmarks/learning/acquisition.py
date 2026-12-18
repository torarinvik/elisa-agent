"""Acquire a vector interface from examples by least squares, and apply it (§36.19).

Run with ``benchmarks/episode_cpu.py learning.acquisition:<name> --kernel
episodes --entry <entry>`` and ``PYTHONPATH`` naming the ``benchmarks``
folder. Each fit maps 256 examples of eight inputs to four outputs.

``vector_fit`` (entry ``fit_affine``) fits from tuples, as
``fit_vector_affine`` is called, checking every number in Python first.
``packed_fit`` (entry ``fit_affine``) fits the same examples packed, with an
``AffineFitting`` reused from fit to fit, as an acquisition loop proposing
candidates does; a candidate's identity digest is made only once it is read.
``applying`` (entry ``apply_affine``) maps 4,096 packed vectors a crossing
with the fitted interface. Checks compare with the map the examples were made
from.

The centered projection controls (entry ``centered_regression``) fit one output
from 4,096 examples of eight inputs, presented either as Python rows or as
packed views. Both compare the fitted slopes with the generating slopes.
"""

from __future__ import annotations

import random
from array import array
from collections.abc import Callable
from itertools import chain

from nca.abi import Contract
from nca.learning.numeric import regression_direction_packed
from nca.learning.projections import _regression_direction
from nca.learning.vector import AffineFitting, VectorAffineAdapter, fit_vector_affine

EXAMPLES, INPUTS, OUTPUTS, APPLIED = 256, 8, 4, 4096
Checked = tuple[Callable[[], int], Callable[[], None]]


def _projection_weights(rng: random.Random) -> list[list[float]]:
    return [[rng.gauss(0.0, 1.0) for _ in range(OUTPUTS)] for _ in range(INPUTS + 1)]


def _examples(count: int) -> tuple[list[tuple[float, ...]], list[tuple[float, ...]]]:
    rng = random.Random(0)
    truth = _projection_weights(rng)
    keys = [tuple(rng.gauss(0.0, 1.0) for _ in range(INPUTS)) for _ in range(count)]
    labels = [tuple(sum(key[i] * truth[i][o] for i in range(INPUTS)) + truth[INPUTS][o] for o in range(OUTPUTS))
              for key in keys]
    return keys, labels


def _close(found: array | tuple[float, ...], wanted: list[tuple[float, ...]]) -> bool:
    return all(abs(value - target) <= 1e-9 for value, target in zip(found, chain.from_iterable(wanted), strict=True))


CONTRACT = Contract(("hypothetical-input",), "hypothetical-output")


def vector_fit() -> Checked:
    """Fit from tuples every run."""
    keys, labels = _examples(EXAMPLES)
    latest = [fit_vector_affine(CONTRACT, keys, labels, cost=1.0)]

    def run() -> int:
        latest[0] = fit_vector_affine(CONTRACT, keys, labels, cost=1.0)
        return EXAMPLES

    def check() -> None:
        if not _close(latest[0].invoke(keys[0]), labels[:1]):
            raise RuntimeError("the fitted map misses the examples it was made from")

    return run, check


def packed_fit() -> Checked:
    """Fit packed examples every run, with buffers kept from fit to fit."""
    keys, labels = _examples(EXAMPLES)
    inputs, outputs = array("d", chain.from_iterable(keys)), array("d", chain.from_iterable(labels))
    fitting = AffineFitting(EXAMPLES, INPUTS, OUTPUTS)
    latest = [fitting.fit(CONTRACT, inputs, outputs, cost=1.0)]

    def run() -> int:
        latest[0] = fitting.fit(CONTRACT, inputs, outputs, cost=1.0)
        return EXAMPLES

    def check() -> None:
        if not _close(latest[0].invoke(keys[0]), labels[:1]):
            raise RuntimeError("the fitted map misses the examples it was made from")

    return run, check


def applying() -> Checked:
    """Map 4,096 packed vectors every run with an interface fitted once."""
    keys, labels = _examples(APPLIED)
    adapter: VectorAffineAdapter = fit_vector_affine(CONTRACT, keys[:EXAMPLES], labels[:EXAMPLES], cost=1.0)
    inputs, outputs = array("d", chain.from_iterable(keys)), array("d", bytes(8 * APPLIED * OUTPUTS))

    def run() -> int:
        adapter.invoke_into(inputs, outputs, APPLIED)
        return APPLIED

    def check() -> None:
        if not _close(outputs, labels):
            raise RuntimeError("the fitted map misses vectors drawn from the same map")

    return run, check


def _centered_projection(packed: bool) -> Checked:
    keys, labels = _examples(APPLIED)
    feedback = [label[0] for label in labels]
    if packed:
        design = array("d", chain.from_iterable(keys))
        targets = array("d", feedback)

        def fit() -> tuple[float, ...]:
            return regression_direction_packed(design, targets, INPUTS)
    else:
        def fit() -> tuple[float, ...]:
            return _regression_direction(keys, feedback)

    latest = [fit()]
    truth = tuple(row[0] for row in _projection_weights(random.Random(0))[:INPUTS])

    def run() -> int:
        latest[0] = fit()
        return APPLIED

    def check() -> None:
        if not _close(latest[0], [truth]):
            raise RuntimeError("the fitted projection differs from the slopes that generated the examples")

    return run, check


def centered_projection() -> Checked:
    """Fit slopes from Python observations, including recurring packing."""
    return _centered_projection(packed=False)


def packed_projection() -> Checked:
    """Fit slopes from packed training observations."""
    return _centered_projection(packed=True)
