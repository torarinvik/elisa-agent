"""A version space of native hypotheses, fitted and asked in Elisa.

``answering`` answers 16,384 packed cases a run with three kept hypotheses
that agree; ``fitting`` refines those three by 16,384 further observations a
run. Run through ``episode_cpu.py``
with ``--entry version_predict`` and ``--entry version_fit``.
"""

from __future__ import annotations

import os
import shutil
import tempfile
from array import array
from collections.abc import Callable
from itertools import accumulate
from pathlib import Path

from nca.learning.version_space import NativeVersionSpace
from nca.retention.testing import LabelledCases

CASES = 16384


def _twins(count: int) -> list[Path]:
    """The echoing test expert at several paths: hypotheses that agree everywhere."""
    folder = Path(tempfile.mkdtemp(prefix="nca-version-space-"))
    return [Path(shutil.copy(os.environ["NCA_BENCH_EXPERT"], folder / f"twin-{index}.so")) for index in range(count)]


def answering() -> tuple[Callable[[], int], Callable[[], None]]:
    space = NativeVersionSpace(_twins(3), LabelledCases([(b"\x05\x09", b"\x05")]), capacity=4, max_candidates=3)
    inputs = [bytes([case % 251, 1 + case % 7]) for case in range(CASES)]
    packed, ends = b"".join(inputs), array("q", accumulate(map(len, inputs)))
    outputs, lengths = bytearray(4 * CASES), array("q", bytes(8 * CASES))
    answered = [0]

    def run() -> int:
        answered[0] = space.predict_into(packed, ends, outputs, lengths)
        return CASES

    def check() -> None:
        if answered[0] != CASES or any(lengths[case] != 1 or outputs[4 * case] != case % 251 for case in range(CASES)):
            raise RuntimeError("unexpected answers from the native version space")

    return run, check


def fitting() -> tuple[Callable[[], int], Callable[[], None]]:
    space = NativeVersionSpace([*_twins(3), Path(os.environ["NCA_BENCH_HESITANT"])],
                               LabelledCases([(b"\x05\xff", b"\x05")]), capacity=4, max_candidates=4)
    observations = LabelledCases([(bytes([case % 251, 1 + case % 7]), bytes([case % 251])) for case in range(CASES)])
    before = [0]

    def run() -> int:
        before[0] = space.fit_evaluations
        space.refine(observations)
        return CASES

    def check() -> None:
        # The inverting hypothesis left at the first observation; the three that echo agree with every further one.
        if space.kept != (0, 1, 2) or space.fit_evaluations - before[0] != 3 * CASES:
            raise RuntimeError("unexpected survivors in the native version space")

    return run, check
