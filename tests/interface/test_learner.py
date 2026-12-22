"""The library's learner decides, screens and evicts as the Python references do, and survives being saved (§43)."""

import ctypes
import os
import random
import sys
from pathlib import Path

import pytest
from agent_library import Learner, Refusal

from nca.retention.native import NativeReplay
from nca.retention.screening import FeasibilityScreen

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


@pytest.fixture(scope="module")
def library(agent_library: Path) -> ctypes.CDLL:
    return ctypes.CDLL(str(agent_library / f"libelisa_agent.{'dylib' if sys.platform == 'darwin' else 'so'}"))


@pytest.fixture(scope="module")
def experts(agent_library: Path) -> dict[str, Path]:
    return {name: agent_library / "experts" / f"{name}.so" for name in ("expert", "hesitant", "judge", "learner")}


def drawn(generator: random.Random) -> tuple[bytes, bytes]:
    """A case whose label suits one of the test libraries, both, or neither."""
    input = bytes([generator.randrange(256), generator.choice([0, 255, generator.randrange(256)])])
    return input, generator.choice([input[:1], bytes([input[0] ^ 255]), bytes([generator.randrange(256)])])


@pytest.mark.parametrize("seed", range(20))
def test_gates_as_the_replay_does_across_a_save(library: ctypes.CDLL, experts: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    confidence = generator.choice([0.0, 0.3, 0.7])
    replay = NativeReplay(capacity=3, max_cases=200, confidence=confidence)
    learner = Learner(library, 3, 1000, confidence=confidence)
    for kind in ("expert", "hesitant", "judge"):
        assert learner.library(experts[kind]) == replay.library(experts[kind])
    routes = generator.randint(1, 4)
    for route in range(routes):
        version, judge = generator.randrange(2), generator.choice([None, 2])
        assert learner.route(version, judge=judge) == replay.route(version, judge=judge) == route
        for _ in range(generator.randint(1, 12)):
            case, passed = drawn(generator), generator.random() < 0.6
            replay.retain(route, *case, passed=passed)
            learner.record(route, *case, passed=passed)
            learner.record(route, *drawn(generator))
    for turn in range(8):
        candidates = {route: generator.randrange(2) for route in range(routes) if generator.random() < 0.6} or {0: 1}
        max_losses, install = generator.randrange(4), generator.random() < 0.5
        expected = replay.gate(candidates, max_losses=max_losses, install=install)
        found = learner.gate(candidates, max_losses=max_losses, install=install)
        # A learner that was resumed asks its current versions again, so only calls may differ.
        assert found[:2] == expected[:2] and found[2] >= expected.calls
        for route in range(routes):
            assert learner.state(route).version == replay.current(route)
            assert route not in candidates or learner.state(route)[3:] == replay.tally(route)
        if turn % 3 == 2:
            resumed = learner.resumed()
            assert resumed.save() == learner.save()
            learner = resumed


@pytest.mark.parametrize("seed", range(20))
def test_screens_as_the_reference_does(library: ctypes.CDLL, experts: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    confidence = generator.choice([0.05, 0.3, 1e-9, 0.999])
    learner = Learner(library, 3, 10**6, screening=confidence)
    route = learner.route(learner.library(experts["expert"]))
    reference = FeasibilityScreen(cases=300, confidence=confidence, key=bytes, separates=bytes.__ne__)
    for _ in range(6):
        count, inputs = generator.randint(2, 120), generator.randint(1, 40)
        tolerance = generator.choice([1e-300, 0.01, 0.1, 0.25, 0.7])
        cases = [(bytes([generator.randrange(inputs)]), bytes([generator.randrange(3)])) for _ in range(count)]
        for case in cases:
            learner.record(route, *case)
        rejected = reference.reject(cases, tolerance)
        assert reference.last is not None
        assert learner.screen(route, count, tolerance) == (rejected, len(reference.last.pairs), reference.last.threshold or -1)
    with pytest.raises(Refusal, match="FEW"):
        learner.screen(route, 2, 0.1)


@pytest.mark.parametrize(("confidence", "needed"), [(0.5, 1), (0.5 - 2**-54, -1)])
def test_a_threshold_is_compared_exactly(library: ctypes.CDLL, experts: dict[str, Path], confidence: float, needed: int) -> None:
    # Two cases refute with one pair where C(2, 1) × 1/8 is at most confidence / 2.
    learner = Learner(library, 1, 100, screening=confidence)
    route = learner.route(learner.library(experts["expert"]))
    learner.record(route, b"a", b"x")
    learner.record(route, b"a", b"y")
    assert learner.screen(route, 2, 0.125) == (needed == 1, 1, needed)


@pytest.mark.parametrize("seed", range(20))
def test_evicts_in_order_and_guards_evidence(library: ctypes.CDLL, experts: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    learner = Learner(library, 9, 10**6)
    version = learner.library(experts["expert"])
    held: dict[int, tuple[int, int, bool]] = {}
    lost = {learner.route(version): 0 for _ in range(2)}
    for _ in range(40):
        for _ in range(generator.randrange(6)):
            route, passed, size = generator.randrange(2), generator.choice([None, True, False]), generator.randint(1, 9)
            held[learner.record(route, bytes(size), b"x", passed=passed)] = (route, size + 1, passed is not None)
            lost[route] = max(0, lost[route] - (passed is not None))
        named = generator.sample(sorted(held), generator.randint(0, min(4, len(held)))) * generator.randint(1, 2)
        forced, needed = generator.random() < 0.3, generator.choice([None, 0, 5, 20])
        removed, freed, kept = [], 0, 0
        for number in dict.fromkeys(named or [number for number in sorted(held) if not held[number][2]]):
            if needed is not None and freed >= needed:
                break
            if held[number][2] and not forced:
                kept += 1
                continue
            removed.append(number)
            freed += held[number][1]
        shrunk = {route: sum(held[number][0] == route and held[number][2] for number in removed) for route in range(2)}
        found = learner.evict(named, needed=-1 if needed is None else needed, forced=forced)
        assert found == ([len(removed), freed, kept], [shrunk[0], shrunk[1]])
        for number in removed:
            del held[number]
        for route in range(2):
            lost[route] += shrunk[route]
            state = learner.state(route)
            assert state.evidence == sum(owner == route and guarded for owner, _, guarded in held.values())
            assert state.experience == sum(owner == route and not guarded for owner, _, guarded in held.values())
            if lost[route] or not state.evidence:
                with pytest.raises(Refusal, match="EVIDENCE"):
                    learner.gate({route: version})
            else:
                learner.gate({route: version}, max_losses=1000)


def test_consolidates_from_its_own_answers(library: ctypes.CDLL, experts: dict[str, Path]) -> None:
    learner = Learner(library, 3, 1000)
    expert, hesitant = learner.library(experts["expert"]), learner.library(experts["hesitant"])
    fitter = learner.library(experts["learner"], fits=True)
    route, wrong, quiet = learner.route(expert), learner.route(hesitant), learner.route(hesitant)
    for value in range(20):
        learner.record(route, bytes([value, 200]), bytes([value]), passed=True)
        # The labels of experience are never shown to the fitting library.
        learner.record(route, bytes([value + 50, 200]), b"?")
        learner.record(wrong, bytes([value, 255]), bytes([value]), passed=True)
        learner.record(wrong, bytes([value, 255]), bytes([value]))
        learner.record(quiet, bytes([value, 0]), bytes([value]), passed=False)
        learner.record(quiet, bytes([value, 0]), bytes([value]))
    done = learner.consolidate(route, fitter)
    assert done == [1, 3, 20, 20, 40] and learner.state(route).version == 3
    assert learner.answer(route, b"\x09\x00") == b"\x09"
    assert learner.consolidate(wrong, fitter)[:2] == [0, -1] and learner.state(wrong).version == hesitant
    assert learner.consolidate(quiet, fitter)[:3] == [-1, -1, 20]
    with pytest.raises(Refusal, match="UNKNOWN"):
        learner.consolidate(route, fitter, [2])
    resumed = learner.resumed()
    assert resumed.answer(route, b"\x09\x00") == b"\x09"
    for _ in range(5):
        assert resumed.consolidate(route, fitter)[0] == 1


def test_refuses_what_it_cannot_do(library: ctypes.CDLL, experts: dict[str, Path]) -> None:
    with pytest.raises(Refusal, match="SETTING"):
        Learner(library, 1, 1, screening=0.0)
    learner = Learner(library, 3, 6)
    route = learner.route(learner.library(experts["expert"]))
    learner.record(route, b"ab", b"a", passed=True)
    learner.record(route, b"ab", b"a")
    with pytest.raises(Refusal, match="FULL"):
        learner.record(route, b"a", b"a")
    with pytest.raises(Refusal, match="SHAPE"):
        learner.record(route, b"", b"a")
    with pytest.raises(Refusal, match="UNAVAILABLE"):
        learner.gate({route: learner.library(Path("/missing.so"))})
    judged = learner.route(0, judge=0)
    with pytest.raises(Refusal, match="SETTING"):
        learner.screen(judged, 2, 0.1)
    image = learner.save()
    for damaged in (b"", image[:-1], image + b"\0", bytes([image[0] ^ 1]) + image[1:]):
        with pytest.raises(Refusal, match="DAMAGED"):
            Learner(library, 3, 6, image=damaged)
