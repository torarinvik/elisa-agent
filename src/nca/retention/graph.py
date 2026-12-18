"""Exact replay of independent cases through prepared native compositions."""

from __future__ import annotations

from array import array
from typing import NamedTuple

from nca import native
from nca.episodes import Packed, PreparedGraph


class GraphReplayVerdict(NamedTuple):
    """Whether the candidate passes both loss limits, and the two comparisons."""

    accepted: bool
    retained_losses: int
    retained_wins: int
    current_losses: int
    current_wins: int


def _program(graph: PreparedGraph) -> dict[str, memoryview | bytes | float]:
    if graph._map_scratch is not None:
        raise ValueError("graph replay needs a prepared graph without map stages")
    return dict(program=graph._program, paths=graph._paths, columns=graph._columns, confidence=graph._confidence)


class PreparedGraphReplay:
    """Replay two versions of the same graph contract through a fixed-size case batch.

    Each case starts with no previous answer and gets the declared budget of
    each graph. An abstention is wrong. Correctness is exact byte equality
    with the supplied nonempty label. The caller supplies trusted baseline
    bits in case order. Experts must give repeatable answers without side effects.
    Use separate instances for concurrent calls.
    """

    def __init__(self, current: PreparedGraph, candidate: PreparedGraph) -> None:
        if current.contract is None or current.contract != candidate.contract:
            raise ValueError("graph replay requires matching typed graph contracts")
        if current.steps != candidate.steps:
            raise ValueError("graph replay requires the same case count for both graphs")
        self._current, self._candidate = _program(current), _program(candidate)
        replay = getattr(native.load("episodes"), "replay_graphs", None)
        if replay is None:
            raise RuntimeError("graph replay requires a native episodes extension with replay_graphs")
        self._replay = replay
        count = current.steps
        self._work = dict(scratch=bytearray(max(len(current._scratch), len(candidate._scratch))),
                          answers=bytearray(count * max(current.capacity, candidate.capacity)),
                          lengths=array("q", [0]) * count, choices=array("q", [0]) * count,
                          staged=bytearray(2 * count))
        self._outcomes = bytearray(2 * count)
        bits = memoryview(self._outcomes).toreadonly()
        self._views = bits[:count], bits[count:]
        self._ready = False

    def gate(self, observations: Packed, labels: Packed, baseline: bytes | bytearray | memoryview, *,
             max_losses: int = 0) -> GraphReplayVerdict:
        """Apply the same case-loss limit against the retained and current outcomes."""
        if type(max_losses) is not int or not 0 <= max_losses < 1 << 63:
            raise ValueError("max_losses must be a nonnegative signed integer")
        cases = dict(inputs=observations.data, input_ends=observations.ends,
                     labels=labels.data, label_ends=labels.ends, baseline=baseline)
        verdict = self._replay(self._current, self._candidate, cases, self._work, max_losses, self._outcomes)
        self._ready = True
        return GraphReplayVerdict(**verdict)

    def outcomes(self) -> tuple[memoryview, memoryview]:
        """Borrow the current and candidate verdict bits of the last successful replay."""
        if not self._ready:
            raise RuntimeError("run graph replay before inspecting outcomes")
        return self._views
