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


def replaying() -> tuple[Callable[[], int], Callable[[], None]]:
    """Count a fresh batch of 64 coded judgements and vote on four alternatives (§53)."""
    from random import Random

    import numpy as np

    from nca.learning.relevance import Relevance, ReplayedRelevance

    rng = Random(712)
    rows = [tuple(rng.randrange(3) for _ in range(8)) for _ in range(64)]
    actions = [i % 4 for i in range(len(rows))]
    verdicts = [i % 3 == 0 for i in range(len(rows))]
    codes = np.array(rows, dtype=np.int64)
    pairs = [(rows[-1], action) for action in range(4)]
    reference = Relevance(8, largest=3, apart=True, odds=True)
    for row, action, good in zip(rows, actions, verdicts, strict=True):
        reference.judge(row, action, good)
    expected = np.array([reference.votes(*pair) for pair in pairs])
    latest = np.empty_like(expected)

    def run() -> int:
        nonlocal latest
        learner = ReplayedRelevance(8, largest=3, odds=True, values={i: i for i in range(3)})
        learner.judge_coded(codes, actions, verdicts)
        latest = learner.votes_many(pairs)
        return len(rows)

    def check() -> None:
        if not np.array_equal(latest, expected):
            raise RuntimeError("replayed votes differ from independent action histories")

    return run, check
