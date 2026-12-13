"""A version space of native hypotheses, fitted and asked in Elisa.

``answering`` answers 16,384 packed cases a run with three kept hypotheses
that agree; ``fitting`` refines those three by 16,384 further observations a
run. ``classifying`` groups eight hypotheses, four that echo and four that
invert, into behaviour classes on a packed pool of 16,384 cases; ``narrowing``
reads 16,384 labelled cases of one goal against the eight ungrouped, and the
four that echo agree with every case, so every case is read. Run through
``episode_cpu.py`` with ``--entry version_predict``, ``version_fit``,
``behaviour_classes`` and ``version_narrow``.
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


def _family() -> list[Path]:
    """Four libraries that echo and four that invert, alternating."""
    twins = _twins(4)
    hesitant = Path(os.environ["NCA_BENCH_HESITANT"])
    folder = twins[0].parent
    inverts = [Path(shutil.copy(hesitant, folder / f"invert-{index}.so")) for index in range(4)]
    return [library for pair in zip(twins, inverts, strict=True) for library in pair]


def classifying() -> tuple[Callable[[], int], Callable[[], None]]:
    space = NativeVersionSpace(_family(), None, capacity=4, max_candidates=8)
    pool = [bytes([case % 251, 255]) for case in range(CASES)]
    packed, ends = b"".join(pool), array("q", accumulate(map(len, pool)))
    classes = array("q", bytes(64))
    kept = bytes(space._kept)

    def run() -> int:
        space._kept = bytearray(kept)
        space.classes_into(packed, ends, classes)
        return CASES

    def check() -> None:
        if tuple(classes) != (0, 1, 0, 1, 0, 1, 0, 1):
            raise RuntimeError("unexpected behaviour classes from the native table")

    return run, check


def narrowing() -> tuple[Callable[[], int], Callable[[], None]]:
    space = NativeVersionSpace(_family(), None, capacity=4, max_candidates=8)
    goal = LabelledCases([(bytes([case % 251, 255]), bytes([case % 251])) for case in range(CASES)])
    found: list[object] = [None]

    def run() -> int:
        found[0] = space.narrow(goal)
        return CASES

    def check() -> None:
        narrowed = found[0]
        if narrowed is None or (narrowed.hypothesis, narrowed.labels) != (0, CASES):
            raise RuntimeError(f"unexpected narrowing {narrowed}")

    return run, check
