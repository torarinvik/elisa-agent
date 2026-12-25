"""Record native routes' behaviour and consolidate them through the native gates (§43.10)."""

import os
import random
import shutil
from pathlib import Path

import pytest
from test_native_replay import KINDS, libraries, replayed_routes

from nca.retention.native import NativeReplay, Recorded
from nca.retention.native_sampled import NativeSampledGate

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
__all__ = ["libraries"]


def twin(kind: str, input: bytes, confidence: float) -> bytes:
    """What a Python twin of a test library answers: ``expert`` echoes the first byte; ``hesitant`` inverts it as
    sure as the second byte says, which may be too unsure to stand."""
    if kind == "expert":
        return input[:1]
    return b"" if input[1] == 0 or input[1] / 255.0 < confidence else bytes([input[0] ^ 255])


def input_of(replay: NativeReplay, case: int) -> bytes:
    return replay.case(case)[0]


def versions(replay: NativeReplay) -> tuple[int, int, int]:
    """How many versions there are, the bytes of parameters in use, and those there is room for."""
    _, _, count, used, room = replay._kernel.store_sizes(replay._store)
    return count, used, room


@pytest.mark.parametrize("seed", range(12))
def test_recorded_answers_are_the_current_versions(libraries: dict[str, Path], seed: int) -> None:
    replay, index = replayed_routes(libraries, seed)
    generator = random.Random(seed)
    cases = [generator.randrange(replay.cases) for _ in range(generator.randint(0, 2 * replay.cases))]
    known = [replay.known(case) for case in range(replay.cases)]
    recorded = replay.record(cases)
    expected = [twin(KINDS[index.index(replay.current(replay.owner(case)))], input_of(replay, case), replay.confidence)
                for case in cases]
    assert [recorded.answer(position) for position in range(len(recorded.cases))] == expected
    assert bytes(recorded.answers[:len(b"".join(expected))]) == b"".join(expected)
    again = replay.record(cases, into=recorded)
    assert again.answers is recorded.answers and [again.answer(position) for position in range(len(again.cases))] == expected
    assert recorded.answered == sum(1 for answer in expected if answer)
    # Recording judges nothing and learns nothing of the versions.
    assert [replay.known(case) for case in range(replay.cases)] == known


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
    # A version that loses a drawn case is not taken into use, and a gate draws from its own replay only.
    refused = replay.consolidate(route, lambda recorded: libraries["hesitant"], drawn, sampler=sampler)
    assert not refused.accepted and refused.retired == () and replay.current(route) == admitted.candidate
    assert sampler.decisions == 3
    other, elsewhere = routed(libraries, 4)
    with pytest.raises(ValueError, match="another replay"):
        other.consolidate(elsewhere, lambda recorded: same, [], sampler=sampler)


def test_selection_takes_the_first_library_that_reproduces_the_route(libraries: dict[str, Path], tmp_path: Path) -> None:
    replay, route = routed(libraries, 40)
    hesitant = replay.library(libraries["hesitant"])
    twins = [replay.library(Path(shutil.copy(libraries["expert"], tmp_path / f"twin-{index}.so"))) for index in range(2)]
    # The inverting library reproduces nothing the echoing version answers, so it is passed over.
    assert replay.consolidate_selected(route, [hesitant], range(40)) is None
    assert replay.current(route) == 0
    taken = replay.consolidate_selected(route, [hesitant, twins[1], twins[0]], range(0, 40, 3))
    assert taken is not None and taken.accepted and taken.candidate == twins[1] and taken.retired == (0,)
    assert taken.examples == 14 and taken.verdict.cases == 40 and replay.current(route) == twins[1]
    # A selection agrees with the two-step consolidation whose fitter makes the same choice.
    other, second = routed(libraries, 40)
    same = other.consolidate(second, lambda recorded: Path(tmp_path / "twin-1.so"), range(0, 40, 3))
    assert (same.accepted, same.verdict.cases, same.examples) == (taken.accepted, taken.verdict.cases, taken.examples)
    for unknown in ([99], []):
        with pytest.raises(RuntimeError):
            replay.consolidate_selected(route, unknown, range(40))


def test_selection_respects_abstentions_and_the_gate(libraries: dict[str, Path], tmp_path: Path) -> None:
    replay = NativeReplay(capacity=3, max_cases=8, confidence=0.5)
    hesitant = replay.library(libraries["hesitant"])
    route = replay.route(hesitant)
    # The current version abstains on the second case, which its baseline got right.
    for input, label in ((b"\x01\xff", b"\xfe"), (b"\x02\x10", b"\xfd"), (b"\x03\xff", b"\xfc")):
        replay.retain(route, input, label, passed=True)
    expert = replay.library(libraries["expert"])
    twin = replay.library(Path(shutil.copy(libraries["hesitant"], tmp_path / "hesitant-twin.so")))
    taken = replay.consolidate_selected(route, [expert, twin], [0, 1, 2])
    # The twin abstains where the version did, so it loses the case the baseline got right.
    assert taken is not None and taken.candidate == twin
    assert not taken.accepted and replay.current(route) == hesitant
    lenient = replay.consolidate_selected(route, [expert, twin], [0, 1, 2], max_losses=1)
    assert lenient is not None and lenient.accepted and replay.current(route) == twin


def test_missing_fit_entry_preserves_route_and_reuses_candidate_slot(libraries: dict[str, Path]) -> None:
    replay, route = routed(libraries, 8)
    current = replay.current(route)
    missing = replay.learner(libraries["hesitant"])
    for _ in range(2):
        with pytest.raises(RuntimeError, match="error code 3"):
            replay.consolidate_fitted(route, missing, range(8))
        assert replay.current(route) == current
        assert versions(replay)[:2] == (2, 0)
    done = replay.consolidate_fitted(route, replay.learner(libraries["learner"]), range(8))
    assert done is not None and done.accepted


def test_fitting_installs_a_learned_version_that_answers_as_the_route_did(libraries: dict[str, Path]) -> None:
    replay, route = routed(libraries, 40)
    learner, expert = replay.learner(libraries["learner"]), replay.current(route)
    cases = list(range(40))
    recorded = [replay.record(cases).answer(position) for position in range(40)]
    done = replay.consolidate_fitted(route, learner, cases)
    assert done is not None and done.accepted and done.examples == 40 and done.verdict.cases == 40
    assert replay.current(route) == done.candidate != expert and done.retired == (expert,)
    assert [replay.record(cases).answer(position) for position in range(40)] == recorded


@pytest.mark.parametrize("cases", [[0], [0, 1, 2], [2, 0, 2], [0, 1, 4], [3, 2, 1]])
def test_fitting_supplies_exact_selected_inputs(libraries: dict[str, Path], cases: list[int]) -> None:
    replay, route = routed(libraries, 6)
    done = replay.consolidate_fitted(route, replay.learner(libraries["learner"]), cases)
    assert done is not None and done.accepted and done.examples == len(cases)
    recorded = replay.record(range(6))
    assert [recorded.answer(i) for i in range(6)] == [bytes([i]) for i in range(6)]


def test_fitting_reuses_retired_slots_and_compacts_their_parameters(libraries: dict[str, Path]) -> None:
    replay, route = routed(libraries, 40)
    learner, cases = replay.learner(libraries["learner"]), list(range(40))
    recorded = [replay.record(cases).answer(position) for position in range(40)]
    candidates = []
    for _ in range(12):
        done = replay.consolidate_fitted(route, learner, cases)
        assert done is not None and done.accepted
        candidates.append(done.candidate)
        assert [replay.record(cases).answer(position) for position in range(40)] == recorded
    # Each fit retires the one before, whose slot and parameters the next but one reuses.
    assert len(set(candidates)) == 2 and versions(replay)[0] == 3
    assert versions(replay)[2] <= 4 * 512
    assert [version for version in range(3) if replay._is_library(version)] == [0, replay.current(route)]


def test_fitting_leaves_a_refused_or_declined_route_unchanged(libraries: dict[str, Path]) -> None:
    # The hesitant version answers wrongly, so a version fitted to it loses what the baseline got right.
    replay = NativeReplay(capacity=3, max_cases=16)
    hesitant = replay.library(libraries["hesitant"])
    route = replay.route(hesitant)
    for value in range(8):
        replay.retain(route, bytes([value, 255]), bytes([value]), passed=True)
    learner = replay.learner(libraries["learner"])
    done = replay.consolidate_fitted(route, learner, range(8))
    assert done is not None and not done.accepted and replay.current(route) == hesitant
    assert versions(replay)[1] == 0
    # Where the version abstains on every case there is nothing to fit, and the slot is free again.
    quiet = replay.route(hesitant)
    for value in range(4):
        replay.retain(quiet, bytes([value, 0]), bytes([value]), passed=False)
    assert replay.consolidate_fitted(quiet, learner, range(8, 12)) is None
    assert replay.current(quiet) == hesitant and versions(replay)[0] == 2
    with pytest.raises(IndexError):
        replay.consolidate_fitted(route, learner + 1, range(8))



def test_mixed_steps_keep_parameters_with_their_versions(libraries: dict[str, Path]) -> None:
    replay = NativeReplay(capacity=3, max_cases=3)
    plain = replay.route(replay.library(libraries["expert"]))
    replay.retain(plain, b"\x01", b"\x01", passed=True)
    learner = replay.learner(libraries["learner"])
    for key in (3, 7):
        route = replay.route(replay.fitted(learner, bytes([key])))
        replay.retain(route, b"\x01", bytes([1 ^ key]), passed=True)
    recorded = replay.record([1, 0, 2, 1, 0])
    assert [recorded.answer(i) for i in range(5)] == [b"\x02", b"\x01", b"\x06", b"\x02", b"\x01"]


def test_fitted_step_never_falls_back_to_plain(libraries: dict[str, Path]) -> None:
    replay, route = routed(libraries, 1)
    # A version with parameters asks for the fitted function. This plain library exports none, and its ordinary step
    # is already resident.
    assert replay.record([0]).answer(0) == b"\x00"
    replay.install(route, replay.fitted(replay.learner(libraries["expert"]), b"k"))
    with pytest.raises(RuntimeError, match="error code 3"):
        replay.record([0])


def test_selection_and_a_callers_fitter_retire_what_they_replace(libraries: dict[str, Path]) -> None:
    replay, route = routed(libraries, 6)
    expert, learner = replay.current(route), replay.learner(libraries["learner"])
    for replaced in (lambda: replay.consolidate_selected(route, [expert], range(6)),
                     lambda: replay.consolidate(route, lambda _: expert, range(6))):
        fitted = replay.consolidate_fitted(route, learner, range(6))
        assert fitted is not None and fitted.accepted and versions(replay)[1] > 0
        done = replaced()
        assert done is not None and done.accepted and done.retired == (fitted.candidate,)
        assert versions(replay)[:2] == (2, 0) and not replay._is_library(fitted.candidate)
