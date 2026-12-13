"""Consolidating a native route from its own recorded behaviour (§43.10).

``consolidating`` is one consolidation a run: the route's current version
answers its 16,384 retained cases in one Elisa call, a fitter that stands for
the caller's own names a registered library that behaves alike, and the replay gate
admits and installs it in a second call. Run through ``episode_cpu.py`` with
``--entry record_answers --entry replay``. ``selecting`` leaves the choice to
Elisa as well: the first offered library that reproduces the recording is
replayed and installed in the same call (``--entry consolidate_selected``).
``fitting`` moves the fit into Elisa too: a registered learner fits the
recording and the fitted version is replayed in the same call
(``--entry consolidate_fitted``).
"""

from __future__ import annotations

import os
import shutil
import tempfile
from array import array
from collections.abc import Callable
from pathlib import Path

from nca.retention.native import NativeConsolidation, NativeReplay, Recorded

CASES = 16384


def consolidating() -> tuple[Callable[[], int], Callable[[], None]]:
    """Each run replaces the route's version by a twin at another path, so every run records, fits and installs."""
    folder = Path(tempfile.mkdtemp(prefix="nca-consolidating-"))
    twins = [Path(shutil.copy(os.environ["NCA_BENCH_EXPERT"], folder / f"twin-{index}.so")) for index in range(2)]
    replay = NativeReplay(capacity=4, max_cases=CASES)
    versions = [replay.library(twin) for twin in twins]
    route = replay.route(versions[0])
    for case in range(CASES):
        replay.retain(route, bytes([case % 251, 1 + case % 7]), bytes([case % 251]), passed=True)
    cases = array("q", range(CASES))
    latest: list[NativeConsolidation | None] = [None]
    seen = [0]

    def distill(recorded: Recorded) -> int:
        seen[0] = recorded.answered
        return versions[1 - replay.current(route)]

    def run() -> int:
        latest[0] = replay.consolidate(route, distill, cases)
        return CASES

    def check() -> None:
        done = latest[0]
        if (done is None or not done.accepted or done.verdict.cases != CASES or done.examples != CASES
                or seen[0] != CASES or replay.current(route) != done.candidate or len(done.retired) != 1):
            raise RuntimeError("unexpected result from native consolidation")

    return run, check


def selecting() -> tuple[Callable[[], int], Callable[[], None]]:
    """Each run offers a library that inverts, which reproduces nothing, and then the version's twin."""
    folder = Path(tempfile.mkdtemp(prefix="nca-selecting-"))
    twins = [Path(shutil.copy(os.environ["NCA_BENCH_EXPERT"], folder / f"twin-{index}.so")) for index in range(2)]
    replay = NativeReplay(capacity=4, max_cases=CASES)
    versions = [replay.library(twin) for twin in twins]
    other = replay.library(Path(os.environ["NCA_BENCH_HESITANT"]))
    route = replay.route(versions[0])
    for case in range(CASES):
        replay.retain(route, bytes([case % 251, 1 + case % 7]), bytes([case % 251]), passed=True)
    cases = array("q", range(CASES))
    offers = {version: array("q", [other, versions[1 - place]]) for place, version in enumerate(versions)}
    latest: list[NativeConsolidation | None] = [None]

    def run() -> int:
        latest[0] = replay.consolidate_selected(route, offers[replay.current(route)], cases)
        return CASES

    def check() -> None:
        done = latest[0]
        if (done is None or not done.accepted or done.verdict.cases != CASES or done.examples != CASES
                or replay.current(route) != done.candidate or len(done.retired) != 1):
            raise RuntimeError("unexpected result from native selection")

    return run, check


def fitting() -> tuple[Callable[[], int], Callable[[], None]]:
    """Each run fits a new version to the current one's answers, which retires the version fitted the run before."""
    replay = NativeReplay(capacity=4, max_cases=CASES)
    route = replay.route(replay.library(Path(os.environ["NCA_BENCH_EXPERT"])))
    learner = replay.learner(Path(os.environ["NCA_BENCH_LEARNER"]))
    for case in range(CASES):
        replay.retain(route, bytes([case % 251, 1 + case % 7]), bytes([case % 251]), passed=True)
    cases = array("q", range(CASES))
    latest: list[NativeConsolidation | None] = [None]

    def run() -> int:
        latest[0] = replay.consolidate_fitted(route, learner, cases)
        return CASES

    def check() -> None:
        done = latest[0]
        if (done is None or not done.accepted or done.verdict.cases != CASES or done.examples != CASES
                or replay.current(route) != done.candidate or len(done.retired) != 1):
            raise RuntimeError("unexpected result from native fitting")

    return run, check
