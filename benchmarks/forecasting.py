"""Score stationary multi-model forecasts on successive episodes."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable
from itertools import cycle
from math import fsum, log

from nca.planner.foretelling import Foretelling, Model


def _fixture() -> tuple[Foretelling, list[list[tuple[int, int | None]]]]:
    def model(index: int) -> Model:
        def estimate(action: object) -> dict[Hashable, float]:
            preferred = (int(action == 1) + 2 * int(action == 2) + index) % 3
            chance = (5 + index // 3) / 16
            return {outcome: chance if outcome == preferred else (1 - chance) / 2
                    for outcome in range(3)}
        return estimate

    models: dict[Hashable, Model] = {index: model(index) for index in range(24)}
    source = Foretelling(models, open=log(1 / 3), share=.075)
    episodes = [
        [(index % 3, None if index % 31 == 0 else (index * 7 + index // 13 + offset) % 3)
         for index in range(768)]
        for offset in range(2)
    ]
    return source, episodes


def _reference(source: Foretelling, episode: list[tuple[int, int | None]]) -> float:
    scores = []
    for action, outcome in episode:
        source.foretell(action)
        scores.append(source.seen(outcome))
    source.record.clear()
    return fsum(scores)


def episodes() -> Callable[[], int]:
    """Include packing the input actions and observations."""
    return _episodes()


def encoded_episodes() -> Callable[[], int]:
    """Score action/outcome codes already produced by a numerical host."""
    return _episodes(encoded=True)


def _episodes(*, encoded: bool = False) -> Callable[[], int]:
    source, schedule = _fixture()
    model = source.prepare((0, 1, 2), (0, 1, 2))
    expected = [_reference(source, schedule[index % 2]) for index in range(6)]
    if any(abs(expected[index] - expected[index + 2]) > 1e-10 for index in (2, 3)):
        raise RuntimeError("forecast reference did not reach its repeating regime")
    graph = [array("q", (code for action, outcome in episode
                         for code in (action, -1 if outcome is None else outcome))) for episode in schedule]
    references = iter(expected[:2])
    steady = cycle(expected[2:4])
    current = 0

    def run() -> int:
        nonlocal current
        score = model.score_encoded(graph[current]) if encoded else model.score(schedule[current])
        reference = next(references, None)
        if reference is None:
            reference = next(steady)
        if abs(score - reference) > 1e-10:
            raise RuntimeError("episodic forecast score disagrees with the interactive reference")
        count = len(schedule[current])
        current = 1 - current
        return count

    return run
