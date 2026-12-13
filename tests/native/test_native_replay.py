"""Replay retained cases through native route versions as the Python replay gate would (§43.4, §43.5)."""

import os
import random
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path

import pytest
from test_episodes import compile_object

from nca.effects import effect_scope, expert_scope
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryRecord, Records, record_store
from nca.retention import replay_gate
from nca.retention.native import NativeReplay

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
KINDS = ("expert", "hesitant")


@pytest.fixture(scope="module")
def libraries(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    directory = tmp_path_factory.mktemp("replay")
    built = {}
    for source in (*KINDS, "judge"):
        target = directory / (source + ".so")
        subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                        compile_object(source, directory), "-o", target], check=True, timeout=10)
        built[source] = target
    return built


@pytest.fixture
def store(tmp_path: Path) -> Iterator[Records]:
    records = record_store(tmp_path / "memory.sqlite", capacity_bytes=1 << 20, read_effect="read",
                           write_effect="write")
    try:
        with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
            yield records
    finally:
        records.close()


def case_of(record: MemoryRecord) -> tuple[bytes, bytes]:
    """A record holds its input's length, its input and its label."""
    return record.payload[1:1 + record.payload[0]], record.payload[1 + record.payload[0]:]


def right(kind: str, judged: bool, case: tuple[bytes, bytes], confidence: float) -> bool:
    """Whether a Python twin of a test library answers a case rightly: ``expert`` echoes the first byte, ``hesitant``
    inverts it as sure as the second byte says, and the judge compares first bytes."""
    input, label = case
    if kind == "expert":
        output = input[:1]
    elif input[1] == 0 or input[1] / 255.0 < confidence:
        return False
    else:
        output = bytes([input[0] ^ 255])
    return output[0] == label[0] if judged else output == label


@pytest.mark.parametrize("seed", range(16))
def test_matches_the_python_replay_gate(libraries: dict[str, Path], store: Records, seed: int) -> None:
    generator = random.Random(seed)
    confidence = generator.choice([0.0, 0.3, 0.7])
    replay = NativeReplay(capacity=3, max_cases=200, confidence=confidence)
    index = {kind: replay.library(libraries[kind]) for kind in KINDS}
    judge = replay.library(libraries["judge"])
    routes: list[tuple[str, bool]] = []
    claims = []
    written = 0
    for route in range(generator.randint(1, 4)):
        routes.append((generator.choice(KINDS), generator.random() < 0.5))
        replay.route(index[routes[-1][0]], judge=judge if routes[-1][1] else None)
        references, bits = [], []
        for _ in range(generator.randint(1, 12)):
            input = bytes([generator.randrange(256), generator.choice([0, 255, generator.randrange(256)])])
            input += bytes(generator.randrange(256) for _ in range(generator.randrange(2)))
            label = generator.choice([input[:1], bytes([input[0] ^ 255]), bytes([input[0] ^ 255, 7]),
                                      bytes([generator.randrange(256)])])
            payload = bytes([len(input)]) + input + label
            references.append(store.append(MemoryRecord("case", payload, "source@1", float(written))))
            written += 1
            bits.append(generator.random() < 0.6)
        claims.append(evaluation(f"route-{route}", benchmark(references), tuple(bits), "lab",
                                 records=tuple(references)))
    replay.retain_attested(store, claims, {"lab"}, {f"route-{route}": route for route in range(len(routes))},
                           case_of)
    for _ in range(4):
        changed = {route: generator.choice(KINDS) for route in range(len(routes)) if generator.random() < 0.6}
        max_losses, install = generator.randrange(3), generator.random() < 0.5
        gate = replay_gate(store, [claims[route] for route in changed], {"lab"},
                           lambda identity, record: right(changed[int(identity[6:])], routes[int(identity[6:])][1],
                                                          case_of(record), confidence),
                           max_cases=200, max_losses=max_losses)
        expected, accepted = {}, gate.accepted
        for result in gate.routes:
            route = int(result.identity[6:])
            current = [right(*routes[route], case_of(store.get(reference)), confidence)
                       for reference in result.records]
            lost = sum(old and not new for old, new in zip(current, result.outcomes, strict=True))
            won = sum(new and not old for old, new in zip(current, result.outcomes, strict=True))
            expected[route] = ((result.losses, result.wins, lost, won), result.outcomes, current)
            accepted = accepted and lost <= max_losses
        verdict = replay.gate({route: index[kind] for route, kind in changed.items()}, max_losses=max_losses,
                              install=install)
        assert verdict.accepted == accepted
        assert verdict.cases == sum(len(outcomes) for _, outcomes, _ in expected.values())
        for route, (tally, outcomes, current) in expected.items():
            cases = [case for case in range(replay.cases) if replay.owner(case) == route]
            assert replay.tally(route) == tally
            assert tuple(replay.outcome(case) for case in cases) == outcomes
            installed = install and accepted
            assert [replay.known(case) for case in cases] == list(outcomes if installed else current)
        if install and accepted:
            routes = [(changed[route], judged) if route in changed else (kind, judged)
                      for route, (kind, judged) in enumerate(routes)]
            assert all(replay.current(route) == index[kind] for route, (kind, _) in enumerate(routes))


def test_known_answers_are_not_asked_again(libraries: dict[str, Path]) -> None:
    replay = NativeReplay(capacity=3, max_cases=4)
    expert, hesitant = replay.library(libraries["expert"]), replay.library(libraries["hesitant"])
    route = replay.route(expert)
    replay.retain(route, bytes([5, 9]), bytes([5]), passed=True)
    replay.retain(route, bytes([6, 9]), bytes([7]), passed=False)
    first = replay.gate({route: hesitant})
    assert (first.accepted, first.cases, first.calls) == (False, 2, 4)
    assert replay.tally(route) == (1, 0, 1, 0)
    assert replay.gate({route: hesitant}).calls == 2
    assert replay.gate({}).cases == 0


def test_a_failed_replay_leaves_what_is_known(libraries: dict[str, Path]) -> None:
    replay = NativeReplay(capacity=3, max_cases=4)
    expert, hesitant = replay.library(libraries["expert"]), replay.library(libraries["hesitant"])
    route = replay.route(expert)
    replay.retain(route, bytes([5, 9]), bytes([5]), passed=True)
    # The hesitant library refuses an input of one byte, after the first case was answered.
    replay.retain(route, bytes([6]), bytes([6]), passed=True)
    with pytest.raises(RuntimeError):
        replay.gate({route: hesitant}, install=True)
    assert [replay.known(case) for case in range(2)] == [None, None]
    assert replay.current(route) == expert
    with pytest.raises(ValueError, match="case budget"):
        replay.retain(route, bytes([1, 1]), bytes([1]), passed=False)
        replay.retain(route, bytes([1, 1]), bytes([1]), passed=False)
        replay.retain(route, bytes([1, 1]), bytes([1]), passed=False)


def test_replays_without_python(libraries: dict[str, Path]) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone test")
    directory = libraries["expert"].parent
    program = directory / "replay"
    subprocess.run(["cc", compile_object("replay", directory), runtime, "-ldl", "-lm", "-o", program],
                   check=True, timeout=10)
    subprocess.run([program], cwd=directory, check=True, timeout=5)
