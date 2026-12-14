"""Judge live: an inquiring learner run against a world library in one native call (§54).

Run with ``benchmarks/episode_cpu.py learning.inquiry:judging --kernel episodes --entry
inquire``, ``PYTHONPATH`` naming the ``benchmarks`` folder and ``NCA_BENCH_WORLD`` naming the
test world built from ``tests/learning/inquiry/inquiry_world.elisa``. Each run is one learner, started
empty, choosing among three offers over six probes for the world's 400 steps, with sets of up
to two probes; it is checked against the choices and view the first run made.
"""

from __future__ import annotations

import os
from collections.abc import Callable
from pathlib import Path

from nca.learning.inquiry import World, WorldRun

STEPS = 400


def judging() -> tuple[Callable[[], int], Callable[[], None]]:
    """A fresh learner judging every step of the world."""
    world = World(Path(os.environ["NCA_BENCH_WORLD"]))
    expected = world.inquire(steps=STEPS, probes=6, largest=2, seed=1)
    latest: list[WorldRun] = [expected]

    def run() -> int:
        latest[0] = world.inquire(steps=STEPS, probes=6, largest=2, seed=1)
        return STEPS

    def check() -> None:
        if latest[0] != expected:
            raise RuntimeError("a run judged otherwise than the first")

    return run, check
