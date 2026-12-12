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
from nca.episodes import Expert, Packed, Workspace


def routed() -> Callable[[], int]:
    """Choose among 32 keyed experts for 256 observations, paying every accepted answer."""
    return _choosing(groups=1)


def routers() -> Callable[[], int]:
    """Choose for 256 observations among three routers, each leading to a group of keyed experts."""
    return _choosing(groups=4)


def _choosing(*, groups: int) -> Callable[[], int]:
    width, steps, count = 16, 256, 32
    generator = random.Random(0)
    chooser = NativeChooser(Path(os.environ["NCA_BENCH_DESCRIBER"]), width=width, sharpness=4.0)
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
    data = bytes(generator.randrange(256) for _ in range(steps * width))
    observations = Packed(data, array("q", range(width, steps * width + 1, width)))
    # Every accepted answer is paid in full, so beliefs stay at one and each batch chooses alike.
    feedback = array("d", [1.0]) * steps
    workspace = Workspace(steps, width)
    budget = 4 * count * steps
    reference = chooser.run(observations, input_type="source", output_type="sink", budget=budget,
                            confidence=0.6, workspace=workspace, feedback=feedback)
    expected = (reference.spent, reference.attempts, reference.accepted, bytes(reference.storage),
                reference.choices.tobytes())
    # The test router leads nowhere where an observation's last byte is below 64.
    if reference.accepted < steps // 2 or reference.attempts < 2 * steps:
        raise RuntimeError("the choosing workload should accept most steps after several askings")

    def run() -> int:
        result = chooser.run(observations, input_type="source", output_type="sink", budget=budget,
                             confidence=0.6, workspace=workspace, feedback=feedback)
        if (result.spent, result.attempts, result.accepted) != expected[:3] or result.storage != expected[3] \
                or result.choices.tobytes() != expected[4]:
            raise RuntimeError("unexpected result from native choosing")
        return steps

    return run
