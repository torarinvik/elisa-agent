"""Record native routes' behaviour and consolidate them through the native gates (§43.10)."""

import os
import random
import shutil
from pathlib import Path

import pytest
from test_native_replay import KINDS, libraries, replayed_routes

from nca.retention.native import NativeReplay, NativeSampledGate, Recorded

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
__all__ = ["libraries"]


def twin(kind: str, input: bytes, confidence: float) -> bytes:
    """What a Python twin of a test library answers: ``expert`` echoes the first byte; ``hesitant`` inverts it as
    sure as the second byte says, which may be too unsure to stand."""
    if kind == "expert":
        return input[:1]
    return b"" if input[1] == 0 or input[1] / 255.0 < confidence else bytes([input[0] ^ 255])


def input_of(replay: NativeReplay, case: int) -> bytes:
    return bytes(replay._inputs[replay._input_ends[case - 1] if case else 0:replay._input_ends[case]])


@pytest.mark.parametrize("seed", range(12))
def test_recorded_answers_are_the_current_versions(libraries: dict[str, Path], seed: int) -> None:
    replay, index = replayed_routes(libraries, seed)
    generator = random.Random(seed)
    cases = [generator.randrange(replay.cases) for _ in range(generator.randint(0, 2 * replay.cases))]
    known = bytes(replay._known)
    recorded = replay.record(cases)
    expected = [twin(KINDS[index.index(replay.current(replay.owner(case)))], input_of(replay, case), replay.confidence)
                for case in cases]
    assert [recorded.answer(position) for position in range(len(recorded.cases))] == expected
    assert bytes(recorded.answers[:len(b"".join(expected))]) == b"".join(expected)
    again = replay.record(cases, into=recorded)
    assert again.answers is recorded.answers and [again.answer(position) for position in range(len(again.cases))] == expected
    assert recorded.answered == sum(1 for answer in expected if answer)
    # Recording judges nothing and learns nothing of the versions.
    assert bytes(replay._known) == known


def test_recording_refuses_too_little_room_and_unknown_cases(libraries: dict[str, Path]) -> None:
    replay = NativeReplay(capacity=3, max_cases=8)
    route = replay.route(replay.library(libraries["expert"]))
    for value in range(4):
        replay.retain(route, bytes([value, 9]), bytes([value]), passed=True)
    assert replay.record([0, 1, 2, 3], room=6).ends[-1] == 4
    # Too little room is the kernel's resource limit, its seventh error.
    with pytest.raises(RuntimeError, match="error code 7"):
        replay.record([0, 1, 2, 3], room=5)
    for unknown in ([4], [-1]):
        with pytest.raises(RuntimeError):
            replay.record(unknown)


def routed(libraries: dict[str, Path], cases: int) -> tuple[NativeReplay, int]:
    """One route served by the echoing expert, every retained case labelled with its echo."""
    replay = NativeReplay(capacity=3, max_cases=cases + 1)
    route = replay.route(replay.library(libraries["expert"]))
    for value in range(cases):
        replay.retain(route, bytes([value % 256, 200]), bytes([value % 256]), passed=True)
    return replay, route


def test_consolidation_installs_only_an_admitted_candidate(libraries: dict[str, Path], tmp_path: Path) -> None:
    replay, route = routed(libraries, 40)
    seen: list[Recorded] = []

    def distilled(kind: str) -> Path:
        return Path(shutil.copy(libraries[kind], tmp_path / (kind + "-distilled.so")))

    def worse(recorded: Recorded) -> Path:
        seen.append(recorded)
        return distilled("hesitant")

    refused = replay.consolidate(route, worse, range(0, 40, 2))
    assert not refused.accepted and refused.retired == () and refused.examples == 20
    assert replay.current(route) == 0
    # The fitter saw the route's own answers and no label.
    assert [seen[0].answer(position) for position in range(20)] == [bytes([value]) for value in range(0, 40, 2)]
    admitted = replay.consolidate(route, lambda recorded: distilled("expert"), range(40))
    assert admitted.accepted and admitted.verdict.cases == 40 and admitted.retired == (0,)
    assert replay.current(route) == admitted.candidate != 0
    other = replay.route(0)
    stray = replay.retain(other, b"\x01\x02", b"\x01", passed=True)
    for foreign in ([40 + 1], [stray]):
        with pytest.raises(RuntimeError):
            replay.consolidate(route, worse, foreign)


def test_sampled_consolidation_trains_only_on_drawn_cases(libraries: dict[str, Path], tmp_path: Path) -> None:
    replay, route = routed(libraries, 400)
    sampler = NativeSampledGate(replay, tolerance=0.2, confidence=0.2, seed=3)
    sampler.add(route, range(400))
    same = Path(shutil.copy(libraries["expert"], tmp_path / "same.so"))
    with pytest.raises(ValueError, match="not drawn"):
        replay.consolidate(route, lambda recorded: same, [next(iter(sampler.unused(route)))], sampler=sampler)
    assert sampler.decide({route: replay.library(libraries["hesitant"])}).index == 0
    drawn = sampler.drawn(route)
    assert drawn
    replay.gate({route: replay.library(libraries["expert"])})
    assert replay.known(drawn[0]) is True
    admitted = replay.consolidate(route, lambda recorded: same, drawn, sampler=sampler)
    assert admitted.accepted and admitted.examples == len(drawn) and admitted.retired == (0,)
    assert replay.current(route) == admitted.candidate
    # What was known of the replaced version's answers is forgotten.
    assert replay.known(drawn[0]) is None
