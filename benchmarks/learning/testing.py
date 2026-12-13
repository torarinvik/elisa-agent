"""Certify and evaluate a frozen native expert on packed labelled cases (§20.22).

Run with ``benchmarks/episode_cpu.py learning.testing:<name> --kernel episodes
--entry <entry>`` and ``PYTHONPATH`` naming the ``benchmarks`` folder, with
``NCA_BENCH_EXPERT`` and ``NCA_BENCH_JUDGE`` naming the test libraries.

``certifying`` (entry ``loss_test``) admits an expert on 4,096 fresh cases
with a positive error cutoff, as an acquisition's final test does.
``evaluating`` (entry ``score``) scores the expert on the same cases and
writes each outcome. Both ask and judge every case in Elisa; the checks
compare the counts with those the cases were made to give. The test expert
and judge answer a case in about 10 ns together, so 4,096 cases are 44 µs of
work a crossing; ``sustained_certifying`` and ``sustained_evaluating`` hand
over four times as many.
"""

from __future__ import annotations

import os
import random
from collections.abc import Callable
from pathlib import Path

from nca.retention.testing import Examiner, LabelledCases

CASES, WRONG, CUTOFF, SCALE = 4096, 37, 64, 4
Checked = tuple[Callable[[], int], Callable[[], None]]


def _setting(count: int) -> tuple[Examiner, LabelledCases]:
    """An echoing expert, a judge of first bytes and cases of which it gets ``WRONG`` wrong."""
    rng = random.Random(0)
    wrong = set(rng.sample(range(count), WRONG))
    cases = []
    for index in range(count):
        byte = rng.randrange(256)
        cases.append((bytes([byte, 1]), bytes([byte ^ 1 if index in wrong else byte])))
    examiner = Examiner(Path(os.environ["NCA_BENCH_EXPERT"]), capacity=2,
                        judge=Path(os.environ["NCA_BENCH_JUDGE"]))
    return examiner, LabelledCases(cases)


def certifying(count: int = CASES) -> Checked:
    """One fresh loss test of ``count`` cases a run."""
    examiner, fresh = _setting(count)
    latest = [examiner.test(fresh, cases=count, max_errors=CUTOFF)]

    def run() -> int:
        latest[0] = examiner.test(fresh, cases=count, max_errors=CUTOFF)
        return count

    def check() -> None:
        if latest[0] != (True, count, count, WRONG, 2 * count):
            raise RuntimeError("the test did not admit the expert on the counts its cases give")

    return run, check


def evaluating(count: int = CASES) -> Checked:
    """One scoring of ``count`` cases a run, into reused outcomes."""
    examiner, labelled = _setting(count)
    outcomes = bytearray(count)
    latest = [examiner.score(labelled, outcomes)]

    def run() -> int:
        latest[0] = examiner.score(labelled, outcomes)
        return count

    def check() -> None:
        scored = latest[0]
        if scored[:4] != (count - WRONG, WRONG, 0, 2 * count) or sum(scored.outcomes) != count - WRONG:
            raise RuntimeError("the scoring miscounted its cases")

    return run, check


def sustained_certifying() -> Checked:
    """One fresh loss test of 16,384 cases a run."""
    return certifying(SCALE * CASES)


def sustained_evaluating() -> Checked:
    """One scoring of 16,384 cases a run."""
    return evaluating(SCALE * CASES)
