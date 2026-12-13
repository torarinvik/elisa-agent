"""Refit how far each source's word is believed over the names an asker has kept (§76.17).

Run with ``benchmarks/episode_cpu.py learning.trust:fitting --kernel episodes
--entry fit_trust`` and ``PYTHONPATH`` naming the ``benchmarks`` folder.
``fitting`` keeps 1,024 names from six sources over four answers, each source
speaking at a standing with chance 0.7, and refits from where the last fit
left the weights, as an asker does after every few names. ``fitting_cold``
starts every fit from the starting weight. Each run is one native fit,
checked against the weights the first fit found.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Hashable

from nca.asking import Trust

NAMES, SOURCES, ANSWERS = 1024, 6, 4


def _kept() -> Trust:
    rng = random.Random(0)
    trust = Trust("namer", 0.9, pull=1.0, every=NAMES)
    for _ in range(NAMES):
        right = rng.randrange(ANSWERS)
        said: dict[Hashable, tuple[float, ...]] = {"namer": tuple(float(answer == right) for answer in range(ANSWERS))}
        for source in range(SOURCES):
            if rng.random() < 0.7:
                lean = 0.3 * source
                said[f"source-{source}"] = tuple(rng.gauss(lean if answer == right else 0.0, 1.0)
                                                 for answer in range(ANSWERS))
        trust.note(said, right)
    return trust


def fitting() -> tuple[Callable[[], int], Callable[[], None]]:
    """Refit from the weights the last fit found."""
    trust = _kept()
    expected = dict(trust.weights)

    def run() -> int:
        trust.fit()
        return NAMES

    def check() -> None:
        if any(abs(trust.weights[source] - weight) > 1e-6 for source, weight in expected.items()):
            raise RuntimeError("a refit moved the fitted weights")

    return run, check


def fitting_cold() -> tuple[Callable[[], int], Callable[[], None]]:
    """Fit from the starting weight every time."""
    trust = _kept()
    expected = dict(trust.weights)

    def run() -> int:
        trust.weights = {}
        trust.fit()
        return NAMES

    def check() -> None:
        if trust.weights != expected:
            raise RuntimeError("a fit from the start found other weights")

    return run, check
