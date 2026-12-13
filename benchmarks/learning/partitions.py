"""Fitting intervals of a measured number to labels (§36.14).

``refining`` is one fit a run: 16,384 ordered observations of four labels,
refined into at most eight intervals with purity ranking equal cuts. Run
through ``episode_cpu.py`` with ``--entry fit_regions``.
"""

from __future__ import annotations

import random
from array import array
from collections.abc import Callable

from nca.learning import numeric

OBSERVATIONS, CLASSES, INTERVALS = 16384, 4, 8


def refining() -> tuple[Callable[[], int], Callable[[], None]]:
    generator = random.Random(0)
    # Each label is commonest on its own stretch of the measured number, with a fifth of the labels astray.
    drawn = sorted((generator.random(), generator.randrange(CLASSES)) for _ in range(OBSERVATIONS))
    ordered = [(value, int(value * INTERVALS) % CLASSES if generator.random() < 0.8 else label)
               for value, label in drawn]
    values, labels = array("d", (value for value, _ in ordered)), array("q", (label for _, label in ordered))
    starts, commonest = array("q", bytes(8 * INTERVALS)), array("q", bytes(8 * INTERVALS))
    count = [0]
    boundaries, table = numeric._region_parameters_reference(ordered, INTERVALS, None, numeric.purity_tiebreak)

    def run() -> int:
        count[0] = numeric.fit_intervals(values, labels, CLASSES, starts, commonest, purity=True)
        return OBSERVATIONS

    def check() -> None:
        if (tuple(values[start] for start in starts[1:count[0]]) != boundaries
                or {index: commonest[index] for index in range(count[0])} != table):
            raise RuntimeError("unexpected intervals from the native fit")

    return run, check
