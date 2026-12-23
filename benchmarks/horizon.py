"""Sustained adaptive horizon decisions with periodic deep audits."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable
from math import inf

from nca.planner.horizon import DepthAudit, Horizon


Episode = list[tuple[Hashable, DepthAudit | None]]


def _fixture() -> tuple[Horizon, tuple[int, ...], list[Episode]]:
    depths = tuple(range(0, 16, 2))
    contexts = tuple(range(48))
    reference = Horizon(depths, lambda depth: depth * .002, rate=.2, settle=4, check=8)
    audits = {}
    for context in contexts:
        sample = DepthAudit(1., {depth: 1. if depth == depths[context % len(depths)] else .75
                                for depth in depths})
        audits[context] = sample
        reference.resume(context, 8)
        reference.judged(context, {depth: sample.best - value for depth, value in sample.choices.items()})
    schedules: list[Episode] = []
    for offset in range(2):
        events: Episode = []
        for repeat in range(128):
            for index in contexts:
                context = (index * 17 + repeat + offset * 7) % len(contexts)
                events.append((context, audits[context] if repeat % 8 == 0 else None))
        schedules.append(events)
    return reference, contexts, schedules


def _sequential(source: Horizon, episode: Episode) -> array[int]:
    depths = array("q")
    for context, audit in episode:
        depths.append(source.depth(context))
        if audit is not None:
            source.judged(context, {depth: audit.best - value for depth, value in audit.choices.items()})
    return depths


def decisions() -> Callable[[], int]:
    return _run(encoded=False)


def encoded_decisions() -> Callable[[], int]:
    return _run(encoded=True)


def prepared_decisions() -> Callable[[], int]:
    return _run(encoded=False, prepared=True)


def _run(*, encoded: bool, prepared: bool = False) -> Callable[[], int]:
    source, contexts, schedules = _fixture()
    batch = source.prepare(contexts)
    expected = [_sequential(source, episode) for episode in schedules]
    snapshots = [batch.prepare_episode(events) for events in schedules] if prepared else []
    packed = []
    for episode in schedules:
        codes, indices, best, values = array("q"), array("q"), array("d"), array("d")
        for index, (context, audit) in enumerate(episode):
            codes.append(contexts.index(context))
            if audit is not None:
                indices.append(index)
                best.append(audit.best)
                values.extend(audit.choices.get(depth, -inf) for depth in source.depths)
        packed.append((codes, indices, best, values))
    output = array("q", [0]) * len(schedules[0])
    for index, episode in enumerate(schedules):
        if encoded:
            batch.run_encoded(*packed[index], output)
            actual = output
        elif prepared:
            actual = snapshots[index]()
        else:
            actual = batch.run(episode)
        if actual != expected[index]:
            raise RuntimeError("native horizon decisions disagree with the sequential reference")
    schedule = 0

    def run() -> int:
        nonlocal schedule
        if encoded:
            batch.run_encoded(*packed[schedule], output)
            depths = output
        elif prepared:
            depths = snapshots[schedule]()
        else:
            depths = batch.run(schedules[schedule])
        # The complete traces are checked at setup. Spot-check the first
        # forced depth and one learned depth in the measured episodes.
        learned = len(contexts)
        if depths[0] != expected[schedule][0] or depths[learned] != expected[schedule][learned]:
            raise RuntimeError("adaptive horizon diverged after setup")
        schedule = 1 - schedule
        return len(depths)

    return run
