"""Sustained native choosing for the episode CPU gate.

``NCA_BENCH_DESCRIBER`` names a library that describes an observation by its bytes,
``NCA_BENCH_EXPERT`` one that echoes its input with full confidence and
``NCA_BENCH_HESITANT`` one whose confidence is its input's second byte, as the
test libraries ``describer``, ``expert`` and ``hesitant`` under ``tests/native`` do.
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
    width, steps, count = 16, 256, 32
    generator = random.Random(0)
    chooser = NativeChooser(Path(os.environ["NCA_BENCH_DESCRIBER"]), width=width, sharpness=4.0)
    libraries = (Path(os.environ["NCA_BENCH_EXPERT"]), Path(os.environ["NCA_BENCH_HESITANT"]))
    for index in range(count):
        keys = [[generator.uniform(-1.0, 1.0) for _ in range(width)] for _ in range(1 + index % 2)]
        chooser.install(Expert(libraries[index % 2], "source", "sink", generator.randint(1, 4)), keys[0])
        for key in keys[1:]:
            chooser.add_key(index, key)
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
    if reference.accepted != steps or reference.attempts < 2 * steps:
        raise RuntimeError("the choosing workload should accept every step after several askings")

    def run() -> int:
        result = chooser.run(observations, input_type="source", output_type="sink", budget=budget,
                             confidence=0.6, workspace=workspace, feedback=feedback)
        if (result.spent, result.attempts, result.accepted) != expected[:3] or result.storage != expected[3] \
                or result.choices.tobytes() != expected[4]:
            raise RuntimeError("unexpected result from native choosing")
        return steps

    return run
