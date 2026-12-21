"""Sustained native choosing for the episode CPU gate.

``NCA_BENCH_DESCRIBER`` names a library that describes an observation by its bytes,
``NCA_BENCH_EXPERT`` one that echoes its input with full confidence,
``NCA_BENCH_HESITANT`` one whose confidence is its input's second byte and
``NCA_BENCH_ROUTER`` one that leads on with its input reversed, as the test
libraries ``describer``, ``expert``, ``hesitant`` and ``router`` under
``tests/native`` do.
"""

from __future__ import annotations

import os
import random
from array import array
from collections.abc import Callable
from pathlib import Path

from nca.choosing import NativeChooser
from nca.episodes import Expert, Packed, Result, Workspace


def routed() -> tuple[Callable[[], int], Callable[[], None]]:
    """Choose among 32 keyed experts for 256 observations, paying every accepted answer."""
    return _choosing(groups=1)


def routers() -> tuple[Callable[[], int], Callable[[], None]]:
    """Choose for 256 observations among three routers, each leading to a group of keyed experts."""
    return _choosing(groups=4)


def exploring() -> tuple[Callable[[], int], Callable[[], None]]:
    """Choose as ``routers`` does while every group explores on its own allowance, from the same state each
    batch."""
    return _choosing(groups=4, exploring=True)


def _choosing(*, groups: int, exploring: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    width, steps, count = 16, 256, 32
    generator = random.Random(0)
    chooser = NativeChooser(Path(os.environ["NCA_BENCH_DESCRIBER"]), width=width, sharpness=4.0,
                            signals=("seldom", "stale") if exploring else (), lasting=20.0)
    libraries = (Path(os.environ["NCA_BENCH_EXPERT"]), Path(os.environ["NCA_BENCH_HESITANT"]))
    for index in range(count):
        keys = [[generator.uniform(-1.0, 1.0) for _ in range(width)] for _ in range(1 + index % 2)]
        chooser.install(Expert(libraries[index % 2], "source", "sink", generator.randint(1, 4)), keys[0],
                        group=0 if groups == 1 else 1 + index % (groups - 1))
        for key in keys[1:]:
            chooser.add_key(index, key)
    for group in range(1, groups):
        key = [generator.uniform(-1.0, 1.0) for _ in range(width)]
        chooser.install(Expert(Path(os.environ["NCA_BENCH_ROUTER"]), "source", "source", 1), key, leads_to=group)
    for group in range(groups if exploring else 0):
        chooser.explore([group], rate=0.25, cap=2.0, trust=2.0)
    data = bytes(generator.randrange(256) for _ in range(steps * width))
    observations = Packed(data, array("q", range(width, steps * width + 1, width)))
    # Every batch starts from the same records and explorings, so each chooses alike.
    feedback = array("d", [1.0]) * steps
    workspace = Workspace(steps, width)
    budget = 4 * count * steps
    start = chooser.snapshot()
    reference = chooser.run(observations, input_type="source", output_type="sink", budget=budget,
                            confidence=0.6, workspace=workspace, feedback=feedback)
    # Result borrows the workspace, which each subsequent batch overwrites.
    expected = reference._replace(storage=reference.storage.copy(), choices=reference.choices[:],
                                  lengths=reference.lengths[:])
    learned = chooser.snapshot()
    # The test router leads nowhere where an observation's last byte is below 64.
    if reference.accepted < steps // 2 or reference.attempts < 2 * steps:
        raise RuntimeError("the choosing workload should accept most steps after several askings")

    latest: list[Result] = [reference]

    def run() -> int:
        chooser.restore(start)
        latest[0] = chooser.run(observations, input_type="source", output_type="sink", budget=budget,
                                confidence=0.6, workspace=workspace, feedback=feedback)
        return steps

    def check() -> None:
        if latest[0] != expected:
            raise RuntimeError("unexpected result from native choosing")
        if chooser.snapshot() != learned:
            raise RuntimeError("unexpected learned state after native choosing")

    return run, check
