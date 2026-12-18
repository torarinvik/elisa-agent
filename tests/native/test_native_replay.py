"""Replay and sample retained cases through native route versions as the Python gates would (§43.4, §43.5, §43.7)."""

import functools
import os
import random
from array import array
import subprocess
import sys
from collections.abc import Callable, Iterator
from dataclasses import replace
from pathlib import Path

import pytest
from test_episodes import compile_object

from nca import native
from nca.effects import effect_scope, expert_scope
from nca.evidence import benchmark, evaluation
from nca.memory import IndexedStore, MemoryBackend, MemoryRecord
from nca.memory.sqlite import record_store
from nca.objects import Attestation
from nca.retention import replay_gate
from nca.retention.native import NativeReplay
from nca.retention.native_sampled import NativeSampledGate
from nca.retention.sampled import SampledGate, decision_level, required_cases
from nca.stats import family_audit_alpha

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
KINDS = ("expert", "hesitant")


@pytest.fixture(scope="module")
def libraries(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    directory = tmp_path_factory.mktemp("replay")
    built = {}
    for source in (*KINDS, "judge", "learner", "source"):
        target = directory / (source + ".so")
        subprocess.run(["cc", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                        compile_object(source, directory), "-o", target], check=True, timeout=10)
        built[source] = target
    return built


@pytest.fixture(params=["sqlite", "indexed"])
def store(tmp_path: Path, request: pytest.FixtureRequest) -> Iterator[MemoryBackend]:
    records: MemoryBackend
    if request.param == "indexed":
        if native.load("indexed_pages") is None:
            pytest.skip("build indexed_pages for indexed replay")
        indexed = IndexedStore(tmp_path / "memory")
        indexed.create_channels(1, 1, capacity_bytes=1 << 20)
        records = indexed.records(read_effect="read", write_effect="write")
    else:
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
def test_matches_the_python_replay_gate(libraries: dict[str, Path], store: MemoryBackend, seed: int) -> None:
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


def replayed_routes(libraries: dict[str, Path], seed: int, extra: Path | None = None) -> tuple[NativeReplay, list[int]]:
    """Random native routes with random retained cases, and the libraries their versions may name."""
    generator = random.Random(seed)
    replay = NativeReplay(capacity=3, max_cases=400, confidence=generator.choice([0.0, 0.3]))
    index = [replay.library(libraries[kind]) for kind in KINDS]
    if extra is not None:
        index.append(replay.library(extra))
    judge = replay.library(libraries["judge"])
    for route in range(generator.randint(1, 5)):
        replay.route(index[generator.randrange(2)], judge=judge if generator.random() < 0.5 else None)
        for _ in range(generator.randint(1, 15)):
            input = bytes([generator.randrange(256), generator.choice([0, 255, generator.randrange(256)])])
            label = generator.choice([input[:1], bytes([input[0] ^ 255]), bytes([generator.randrange(256)])])
            replay.retain(route, input, label, passed=generator.random() < 0.6)
    return replay, index


@pytest.mark.parametrize("seed", range(8))
def test_a_replay_batch_matches_proposals_one_at_a_time(libraries: dict[str, Path], seed: int) -> None:
    alone, index = replayed_routes(libraries, seed)
    together, _ = replayed_routes(libraries, seed)
    generator = random.Random(seed + 100)
    # Large budgets accept most proposals, so installed versions change what later ones replay against.
    max_losses, install = generator.choice([0, 2, 100]), seed % 4 != 3
    proposals = [{route: generator.choice(index[:2]) for route in range(len(alone)) if generator.random() < 0.4}
                 for _ in range(10)]
    expected = []
    for proposal in proposals:
        verdict = alone.gate(proposal, max_losses=max_losses, install=install)
        expected.append(((verdict.accepted, verdict.cases, verdict.calls),
                         [alone.tally(route) for route in range(len(alone))]))
    rows = together.encode(proposals)
    verdicts, tallies = array("q", bytes(24 * len(proposals))), array("q", bytes(32 * len(rows)))
    assert together.replay_encoded(rows, verdicts, tallies, max_losses=max_losses, install=install) == sum(
        cases for (_, cases, _), _ in expected)
    width = len(together)
    for row, (expected_verdict, tally) in enumerate(expected):
        assert tuple(verdicts[3 * row:3 * row + 3]) == expected_verdict
        assert [tuple(tallies[4 * (row * width + route):4 * (row * width + route) + 4])
                for route in range(width)] == tally
    assert [together.current(route) for route in range(width)] == [alone.current(route) for route in range(width)]
    assert [(together.known(case), together.outcome(case)) for case in range(together.cases)] == [
        (alone.known(case), alone.outcome(case)) for case in range(alone.cases)]


def test_a_failed_proposal_keeps_the_batch_before_it(libraries: dict[str, Path], tmp_path: Path) -> None:
    replay, index = replayed_routes(libraries, 3, extra=tmp_path / "missing.so")
    hesitant, missing = index[1], index[2]
    rows = replay.encode([{0: hesitant}, {0: missing}, {0: hesitant}])
    verdicts, tallies = array("q", [7] * 9), array("q", bytes(32 * len(rows)))
    known = [replay.known(case) for case in range(replay.cases)]
    episodes = native.load("episodes")
    assert episodes is not None
    with pytest.raises(episodes.EpisodeError) as failure:
        replay.replay_encoded(rows, verdicts, tallies, install=True, max_losses=1000)
    assert failure.value.code == 3
    assert verdicts[0] == 1 and replay.current(0) == hesitant and tuple(verdicts[6:]) == (7, 7, 7)
    assert known != [replay.known(case) for case in range(replay.cases)]


def test_failed_replay_does_not_publish_partial_scratch(libraries: dict[str, Path], tmp_path: Path) -> None:
    replay = NativeReplay(capacity=3, max_cases=3)
    expert = replay.library(libraries["expert"])
    other = replay.library(libraries["hesitant"])
    missing = replay.library(tmp_path / "missing.so")
    for _ in range(3):
        route = replay.route(expert)
        replay.retain(route, b"ab", b"a", passed=True)
    # The first proposal commits only route 2. The next processes route 0
    # before failing on route 1. Neither case may become known.
    rows = replay.encode([{2: other}, {0: other, 1: missing}, {0: other}])
    verdicts = array("q", [7] * 9)
    tallies = array("q", [7] * 36)
    episodes = native.load("episodes")
    assert episodes is not None
    with pytest.raises(episodes.EpisodeError) as failure:
        replay.replay_encoded(rows, verdicts, tallies, install=True, max_losses=1)
    assert failure.value.code == 3
    assert [replay.current(i) for i in range(3)] == [expert, expert, other]
    assert replay.known(0) is replay.known(1) is None
    assert replay.known(2) is not None
    assert list(tallies[:8]) == [0] * 8
    assert list(tallies[12:]) == [7] * 24
    assert verdicts[4] == 1 and list(verdicts[6:]) == [7] * 3


def test_libraries_stay_open_up_to_the_limit(libraries: dict[str, Path]) -> None:
    replay, index = replayed_routes(libraries, 5)
    proposal = {route: index[1] for route in range(len(replay))}
    # The first replay also learns what the current versions answer.
    replay.gate(proposal, max_losses=100)
    expected = replay.gate(proposal, max_losses=100)
    try:
        assert native.keep_libraries(0) == 0
        assert replay.gate(proposal, max_losses=100) == expected
        assert native.keep_libraries(64) == 0
        # The current versions, the candidates and the judge stay open after the call that used them.
        used = {replay.current(route) for route in range(len(replay))} | {index[1]}
        judged = any(replay._routes[2 * route + 1] >= 0 for route in range(len(replay)))
        assert replay.gate(proposal, max_losses=100) == expected
        assert native.keep_libraries(64) == len(used) + judged
        # Past the limit the least recently used close, and a later call opens them again.
        assert native.keep_libraries(1) == 1
        assert [replay.gate(proposal, max_losses=100) for _ in range(3)] == [expected] * 3
        assert native.keep_libraries(1) == 1
    finally:
        native.keep_libraries(native.RESIDENT_LIBRARIES)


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


def attested(store: MemoryBackend, generator: random.Random, identity: str, count: int, written: int,
             baseline: Callable[[tuple[bytes, bytes]], bool]) -> Attestation:
    """A trusted evaluation of ``count`` fresh random cases, each written at a distinct time after ``written``, whose
    baseline is right as ``baseline`` says but for one case in twenty, drawn at random."""
    references, bits = [], []
    for offset in range(count):
        input = bytes([generator.randrange(256), generator.choice([0, 255, generator.randrange(256)])])
        label = generator.choice([input[:1], bytes([input[0] ^ 255]), bytes([generator.randrange(256)])])
        references.append(store.append(MemoryRecord("case", bytes([len(input)]) + input + label, "source@1",
                                                    float(written + offset))))
        bits.append(baseline((input, label)) if generator.random() < 0.95 else generator.random() < 0.5)
    return evaluation(identity, benchmark(references), tuple(bits), "lab", records=tuple(references))


@pytest.mark.parametrize("seed", range(16))
def test_matches_the_python_sampled_gate(libraries: dict[str, Path], store: MemoryBackend, seed: int) -> None:
    generator = random.Random(seed)
    confidence = generator.choice([0.0, 0.3, 0.7])
    tolerance, risk = generator.choice([0.2, 0.35, 0.5]), generator.choice([0.1, 0.3, 0.6])
    replay = NativeReplay(capacity=3, max_cases=2000, confidence=confidence)
    index = {kind: replay.library(libraries[kind]) for kind in KINDS}
    judge = replay.library(libraries["judge"])
    routes = [(generator.choice(KINDS), generator.random() < 0.5) for _ in range(generator.randint(1, 4))]
    for kind, judged in routes:
        replay.route(index[kind], judge=judge if judged else None)
    names = {f"route-{route}": route for route in range(len(routes))}
    # Each route's baseline follows one version, so a candidate of that version usually loses nothing.
    baselines = [functools.partial(right, generator.choice(KINDS), judged, confidence=confidence)
                 for _, judged in routes]
    written, made = 0, 0
    claims = []
    for identity, route in names.items():
        claims.append(attested(store, generator, identity, generator.randint(3, 40), written, baselines[route]))
        written += 40
    python = SampledGate(store, claims, {"lab"}, tolerance=tolerance, confidence=risk, seed=seed, max_cases=2000)
    gate = NativeSampledGate(replay, tolerance=tolerance, confidence=risk, seed=seed)
    gate.add_attested(store, claims, {"lab"}, names, case_of)
    for _ in range(8):
        if generator.random() < 0.3:
            identity = generator.choice(list(names))
            more = [attested(store, generator, identity, generator.randint(1, 20), written, baselines[names[identity]])]
            written += 20
            python.add(more)
            gate.add_attested(store, more, {"lab"}, names, case_of)
        changed = {route: generator.choice(KINDS) for route in range(len(routes)) if generator.random() < 0.6}
        decision = python.decide(
            [f"route-{route}" for route in changed],
            lambda identity, record, baseline: baseline and not right(
                changed[names[identity]], routes[names[identity]][1], case_of(record), confidence))
        verdict = gate.decide({route: index[kind] for route, kind in changed.items()})
        made += decision.index is not None
        assert (verdict.index, verdict.cases, verdict.accepted) == (decision.index, decision.cases, decision.accepted)
        assert verdict.insufficient == tuple(names[identity] for identity in decision.insufficient)
        assert verdict.losses == tuple((names[result.identity], result.losses) for result in decision.routes)
        for identity, route in names.items():
            assert tuple(gate.record(case) for case in gate.drawn(route)) == python.drawn(identity)
            assert gate.remaining(route) == python.remaining(identity)
    assert gate.decisions == made


@pytest.mark.parametrize("seed", range(4))
def test_draws_as_many_cases_as_the_python_bound(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    replay = NativeReplay(capacity=3, max_cases=0)
    expert = replay.library(libraries["expert"])
    for _ in range(4):
        replay.route(expert)
    for _ in range(50):
        tolerance = generator.choice([10 ** generator.uniform(-9, -0.01), generator.uniform(0.01, 0.99)])
        risk = generator.choice([10 ** generator.uniform(-12, -0.01), generator.uniform(0.01, 0.99)])
        affected = generator.randint(1, 4)
        # No pool holds a case, so every decision is refused with the number of cases it would draw.
        verdict = NativeSampledGate(replay, tolerance=tolerance, confidence=risk, seed=seed).decide(
            dict.fromkeys(range(affected), expert))
        level = family_audit_alpha(decision_level(risk, 0), affected)
        assert (verdict.index, verdict.cases) == (None, required_cases(tolerance, level))
        assert verdict.insufficient == tuple(range(affected)) and not verdict.accepted


def test_a_failed_decision_still_consumes_its_cases(libraries: dict[str, Path], tmp_path: Path) -> None:
    replay = NativeReplay(capacity=3, max_cases=40)
    missing = replay.library(tmp_path / "missing.so")
    route = replay.route(replay.library(libraries["expert"]))
    cases = [replay.retain(route, bytes([value, 9]), bytes([value]), passed=True) for value in range(40)]
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    gate.add(route, cases)
    episodes = native.load("episodes")
    assert episodes is not None
    with pytest.raises(episodes.EpisodeError) as failure:
        gate.decide({route: missing})
    assert failure.value.code == 3  # The candidate's library is unavailable.
    assert gate.decisions == 1 and len(gate.drawn(route)) == 40 - gate.remaining(route) > 0
    accepted = gate.decide({route: replay.current(route)})
    assert accepted.index == 1 and accepted.accepted and accepted.losses == ((route, 0),)


def sampled_routes(libraries: dict[str, Path], seed: int) -> tuple[NativeSampledGate, list[dict[int, int]]]:
    """A gate over random native routes and pools, and random proposals, some changing no route."""
    generator = random.Random(seed)
    replay = NativeReplay(capacity=3, max_cases=1000)
    index = [replay.library(libraries[kind]) for kind in KINDS]
    judge = replay.library(libraries["judge"])
    gate = NativeSampledGate(replay, tolerance=generator.choice([0.3, 0.5]), confidence=0.4, seed=seed)
    for route in range(4):
        replay.route(index[route % 2], judge=judge if generator.random() < 0.5 else None)
        cases = []
        for _ in range(generator.randint(5, 60)):
            input = bytes([generator.randrange(256), generator.choice([0, 255, generator.randrange(256)])])
            # Mostly what the route's own version answers: the first byte, or it inverted.
            label = bytes([input[0] ^ (255 if (route % 2 == 1) != (generator.random() < 0.1) else 0)])
            cases.append(replay.retain(route, input, label, passed=generator.random() < 0.8))
        gate.add(route, cases)
    proposals = [{route: index[route % 2 if generator.random() < 0.7 else 1 - route % 2] for route in range(4)
                  if generator.random() < 0.4} for _ in range(12)]
    return gate, proposals


@pytest.mark.parametrize("seed", range(6))
def test_a_batch_decides_as_decisions_one_at_a_time(libraries: dict[str, Path], seed: int) -> None:
    alone, proposals = sampled_routes(libraries, seed)
    together, _ = sampled_routes(libraries, seed)
    expected = [alone.decide(proposal) for proposal in proposals]
    rows = together.encode(proposals)
    verdicts, losses = array("q", bytes(32 * len(proposals))), array("q", bytes(8 * len(rows)))
    trial = array("q", verdicts)
    assert together.decide_encoded(rows, trial, array("q", losses), commit=False) == sum(
        verdict.cases for verdict in expected if verdict.index is not None)
    assert together.decisions == 0 and all(together.drawn(route) == () for route in range(4))
    together.decide_encoded(rows, verdicts, losses)
    assert trial == verdicts
    for row, (proposal, verdict) in enumerate(zip(proposals, expected, strict=True)):
        index = -1 if verdict.index is None else verdict.index
        assert tuple(verdicts[4 * row:4 * row + 4]) == (index, verdict.cases, verdict.accepted, verdict.calls)
        lost = verdict.losses or tuple((route, -1) for route in verdict.insufficient)
        assert all(losses[4 * row + route] == count for route, count in lost)
    assert together.decisions == alone.decisions
    assert all(together.drawn(route) == alone.drawn(route) for route in range(4))


def test_samples_without_python(libraries: dict[str, Path]) -> None:
    runtime = os.environ.get("ELISA_RUNTIME_OBJ")
    if not runtime:
        pytest.skip("set ELISA_RUNTIME_OBJ to link the standalone test")
    directory = libraries["expert"].parent
    program = directory / "sampling"
    subprocess.run(["cc", compile_object("sampling", directory), runtime, "-ldl", "-lm", "-o", program],
                   check=True, timeout=10)
    subprocess.run([program], cwd=directory, check=True, timeout=5)


def test_pool_admission_never_recycles_a_case(libraries: dict[str, Path]) -> None:
    replay = NativeReplay(capacity=3, max_cases=20)
    route = replay.route(replay.library(libraries["expert"]))
    cases = [replay.retain(route, bytes([i, 9]), bytes([i]), passed=True) for i in range(20)]
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    gate.add(route, cases + cases)
    assert gate.remaining(route) == len(cases)
    assert gate.decide({route: replay.current(route)}).accepted
    drawn = gate.drawn(route)
    gate.add(route, cases)
    assert drawn and gate.remaining(route) == len(cases) - len(drawn)
    assert gate.unused(route).isdisjoint(drawn)


def test_pool_admission_retries_after_conversion_failure(store: MemoryBackend, tmp_path: Path) -> None:
    replay = NativeReplay(capacity=3, max_cases=2)
    route = replay.route(replay.library(tmp_path / "unused.so"))
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    refs = tuple(store.append(MemoryRecord("case", bytes([1, i, i]), "source", i)) for i in range(2))
    claim = evaluation("old", benchmark(refs), (True, False), "lab", records=refs)
    routes = {"old": route}

    def convert(record: MemoryRecord) -> tuple[bytes, bytes]:
        if record.ref == refs[1]:
            raise ValueError("conversion failed")
        return case_of(record)

    with pytest.raises(ValueError, match="conversion failed"):
        replay.retain_attested(store, [claim], {"lab"}, routes, convert)
    assert replay.cases == 0
    with pytest.raises(ValueError, match="conversion failed"):
        gate.add_attested(store, [claim], {"lab"}, routes, convert)
    assert replay.cases == 0 and not gate.knows(route)
    gate.add_attested(store, [claim], {"lab"}, routes, case_of)
    gate.add_attested(store, [claim], {"lab"}, routes, convert)
    assert replay.cases == gate.remaining(route) == 2
    assert {gate.record(i) for i in gate.unused(route)} == set(refs)


def test_fresh_admission_distinguishes_duplicates_from_overlapping_claims(
    store: MemoryBackend, tmp_path: Path,
) -> None:
    replay = NativeReplay(capacity=3, max_cases=2)
    route = replay.route(replay.library(tmp_path / "unused.so"))
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    refs = tuple(store.append(MemoryRecord("case", bytes([1, i, i]), "source", 0)) for i in (7, 8))
    repeated = refs[:1] * 2
    both = evaluation("a", benchmark(refs), (True, False), "lab", records=refs)
    duplicate = replace(both, claim={**both.claim, "records": list(repeated),
                                     "benchmark": benchmark(repeated), "outcomes": "11"})
    with pytest.raises(ValueError, match="invalid retained evaluation"):
        gate.add_attested(store, [duplicate], {"lab"}, {"a": route}, case_of)
    assert replay.cases == 0 and not gate.knows(route)
    first = evaluation("a", benchmark(refs[:1]), (True,), "lab", records=refs[:1])
    gate.add_attested(store, [first, both], {"lab"}, {"a": route}, case_of)
    assert replay.cases == gate.remaining(route) == 2


def test_pool_admission_checks_aliases_by_route(store: MemoryBackend, tmp_path: Path) -> None:
    replay = NativeReplay(capacity=3, max_cases=2)
    route = replay.route(replay.library(tmp_path / "unused.so"))
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    refs = (store.append(MemoryRecord("case", bytes([1, 7, 7]), "source", 0)),)
    routes = {"a": route, "b": route}
    first, alias = (evaluation(name, benchmark(refs), (True,), "lab", records=refs) for name in routes)
    conflict = evaluation("b", benchmark(refs), (False,), "lab", records=refs)
    with pytest.raises(ValueError, match="disagree"):
        gate.add_attested(store, [first, conflict], {"lab"}, routes, case_of)
    assert replay.cases == 0 and not gate.knows(route)
    gate.add_attested(store, [first, alias], {"lab"}, routes, case_of)
    assert replay.cases == gate.remaining(route) == 1
    with pytest.raises(ValueError, match="disagree"):
        gate.add_attested(store, [conflict], {"lab"}, routes, case_of)
    assert replay.cases == gate.remaining(route) == 1


def test_native_pool_checks_all_owners_before_compacting() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    owners = array("q", [0] * 17 + [1])
    for invalid in (-1, 17, 18):
        cases = array("q", [16, 0, 8, invalid])
        membership = bytearray([0, 1, 0])
        with pytest.raises(episodes.EpisodeError):
            episodes.admit_cases(0, owners, membership, cases)
        assert list(cases) == [16, 0, 8, invalid]
        assert membership == bytes([0, 1, 0])
    cases = array("q", [16, 0, 16, 8, 7, 15, 7])
    with pytest.raises(episodes.EpisodeError):
        episodes.admit_cases(0, owners, bytearray(2), cases)
    assert episodes.admit_cases(0, owners, membership, cases) == 4
    assert list(cases[:4]) == [16, 0, 7, 15]
    assert membership == bytes([129, 129, 1])
    assert episodes.admit_cases(0, owners, membership, cases) == 0


def test_pool_growth_preserves_membership_and_input(tmp_path: Path) -> None:
    replay = NativeReplay(capacity=3, max_cases=40)
    route = replay.route(replay.library(tmp_path / "unused.so"))
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    for size in (1, 8, 9, 17, 40):
        while replay.cases < size:
            replay.retain(route, b"x", b"y", passed=True)
        candidates = list(range(size)) * 2
        packed = array("q", candidates)
        gate.add(route, packed)
        gate.add(route, candidates)
        assert list(packed) == candidates == list(range(size)) * 2
        assert gate.remaining(route) == size
    for invalid in (True, -1, 1 << 80, 40):
        with pytest.raises(ValueError, match="pooled case"):
            gate.add(route, [invalid])
    assert gate.remaining(route) == 40


@pytest.mark.parametrize("seed", [0, 17, -(2**97 + 3)])
def test_pool_shuffle_consumes_only_fresh_draws(seed: int) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    reference = random.Random(seed)
    state = array("I", reference.getstate()[1])
    owners = array("q", [1]) * 5000
    membership = bytearray(625)
    start = 0
    for size in (0, 1, 2, 31, 32, 33, 623, 624, 625, 2048):
        expected = list(range(start, start + size))
        batch = array("q", [*range(min(start, 5)), *expected, *expected])
        start += size
        order = array("q", [-1]) * size
        permutation_state = state[:]
        assert episodes.sample_order(permutation_state, order)
        reference.shuffle(expected)
        assert [start - size + index for index in order] == expected
        assert tuple(permutation_state) == reference.getstate()[1]
        count = episodes.pool_cases(1, owners, membership, batch, state)
        assert count == size and list(batch[:count]) == expected
        assert tuple(state) == reference.getstate()[1]


def test_rejected_admission_preserves_shuffle_and_membership() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    owners = array("q", [0, 0, 1])
    initial = array("I", random.Random(7).getstate()[1])
    bad = initial[:]
    bad[-1] = 625
    for state, last in ((initial[:-1], 1), (bad, 1), (initial, 2)):
        membership = bytearray(1)
        batch = array("q", [0, last])
        before = state[:], membership[:], batch[:]
        if state is not initial:
            assert not episodes.sample_order(state, batch)
            assert (state, membership, batch) == before
        with pytest.raises(episodes.EpisodeError):
            episodes.pool_cases(0, owners, membership, batch, state)
        assert (state, membership, batch) == before


def test_sampled_pool_growth_preserves_draws_and_caller_storage(libraries: dict[str, Path]) -> None:
    replay = NativeReplay(capacity=3, max_cases=64)
    expert = replay.library(libraries["expert"])
    first = replay.route(expert)
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    batch = array("q", (replay.retain(first, bytes([i, 9]), bytes([i]), passed=True) for i in range(32)))
    gate.add(first, batch)
    del batch[:]
    assert gate.decide({first: expert}).accepted
    drawn = gate.drawn(first)
    second = replay.route(expert)
    gate.add(second, [replay.retain(second, bytes([i, 9]), bytes([i]), passed=True) for i in range(32)])
    assert gate.decisions == 1 and gate.drawn(first) == drawn and gate.drawn(second) == ()
    assert gate.decide({second: expert}).accepted
    assert gate.decisions == 2 and gate.drawn(first) == drawn
    assert gate.drawn(second) and set(gate.drawn(second)) <= set(range(32, 64))


def test_native_withdrawal_preserves_order_and_retires_draws(libraries: dict[str, Path]) -> None:
    replay = NativeReplay(capacity=3, max_cases=32)
    route = replay.route(replay.library(libraries["expert"]))
    cases = [replay.retain(route, bytes([i, 9]), bytes([i]), passed=True) for i in range(24)]
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    gate.add(route, cases)
    proposal = {route: replay.current(route)}
    assert gate.decide(proposal).accepted
    drawn = gate.drawn(route)
    unused = gate.unused(route)
    first = min(unused)
    batch = array("q", [drawn[0], first, first])
    assert gate.withdraw(route, batch) == 1
    assert list(batch) == [drawn[0], first, first]
    assert gate.decisions == 1 and gate.drawn(route) == drawn[1:]
    assert gate.unused(route) == unused - {first}
    assert gate.withdraw(route, batch) == 0
    gate.add(route, batch)
    assert gate.unused(route) == unused
    assert gate.withdraw(route, sorted(unused)) == len(unused)
    assert not gate.decide(proposal).accepted
    assert gate.decisions == 1


@pytest.mark.parametrize("retire", [False, True])
@pytest.mark.parametrize("removed", [(0, 2, 3, 1, 4), (2, 3, 3, 4), (), (4,), (4, 4, 1), (4, 4, 4, 4)])
def test_withdrawal_separates_drawn_unused_and_absent_cases(retire: bool, removed: tuple[int, ...]) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    # The first two have been drawn. Case 4 was previously withdrawn unused.
    initial = (0, 2, 3, 1)
    pool = array("q", initial)
    positions = array("q", [2, 9])
    membership = bytearray([15])
    kept = episodes.withdraw_cases(0, array("q", [0] * 5), membership, pool, positions, array("q", removed), retire)
    expected = [case for case in initial if case not in removed]
    assert kept == len(expected)
    assert list(pool[:kept]) == expected
    assert list(positions) == [sum(case not in removed for case in initial[:2]), 9]
    marked = set(initial) | set(removed) if retire else set(initial[:2]) | set(expected)
    assert membership == bytes([sum(1 << index for index in marked)])


@pytest.mark.parametrize("invalid", [-1, 4, 5])
def test_retirement_retry_validates_absent_owners_before_publication(invalid: int) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    owners = array("q", [0, 0, 0, 0, 1])
    positions = array("q", [1, 0, 4])
    pool = array("q", [2, 0, 1])
    membership = bytearray([7])
    with pytest.raises(episodes.EpisodeError):
        episodes.withdraw_cases(0, owners, membership, pool, positions, array("q", [3, invalid]), True)
    assert list(positions) == [1, 0, 4] and list(pool) == [2, 0, 1] and membership == bytes([7])


def test_native_withdrawal_rejects_bad_route_membership_before_writing() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    owners = array("q", [0, 0, 1])
    for invalid in (-1, 2, 3):
        positions = array("q", [1, 0, 4])
        pool = array("q", [1, 0])
        membership = bytearray([7])
        with pytest.raises(episodes.EpisodeError):
            episodes.withdraw_cases(0, owners, membership, pool, positions, array("q", [1, 0, invalid]))
        assert list(positions) == [1, 0, 4] and list(pool) == [1, 0] and membership == bytes([7])


@pytest.mark.parametrize(("indices", "bits"), [([1, 1], 2), ([0, 1], 1)])
def test_native_withdrawal_cannot_clear_a_draw_by_malformed_pool(indices: list[int], bits: int) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    positions = array("q", [1, 7])
    pool = array("q", indices)
    membership = bytearray([bits])
    with pytest.raises(episodes.EpisodeError):
        episodes.withdraw_cases(0, array("q", [0, 0]), membership, pool, positions, array("q", [1]))
    assert list(positions) == [1, 7] and list(pool) == indices and membership == bytes([bits])


def test_native_eviction_retires_only_committed_cases(store: MemoryBackend, tmp_path: Path) -> None:
    from nca.retention.eviction import candidates, evict, protected

    replay = NativeReplay(capacity=3, max_cases=12)
    version = replay.library(tmp_path / "unused.so")
    routes = {name: replay.route(version) for name in ("first", "second")}
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    refs = tuple(store.append(MemoryRecord("case", bytes([1, i, i]), "source", i)) for i in range(3))
    claims = [evaluation(name, benchmark(refs), (True,) * 3, "lab", records=refs) for name in routes]
    gate.add_attested(store, claims, {"lab"}, routes, case_of)
    unlinked = replay.retain(0, b"x", b"y", passed=True)
    gate.add(0, [unlinked])
    guard = protected(sampler=gate)
    assert guard == frozenset(refs) and not candidates(store, guard, gate)
    assert evict(store, refs, sampler=gate).kept == refs
    with pytest.raises(KeyError):
        evict(store, [refs[0], "absent", refs[1]], sampler=gate, forced=True)
    assert protected(sampler=gate) == frozenset(refs[1:])
    result = evict(store, [refs[1]], sampler=gate, forced=True)
    assert result.withdrawn == {"0": 1, "1": 1}
    for route in routes.values():
        gate.add(route, [route * 3, route * 3 + 1])
    assert gate.unused(0) == {2, unlinked} and gate.unused(1) == {5}
    assert gate.withdraw(0, [2]) == 1
    assert evict(store, [refs[2]], sampler=gate, forced=True).withdrawn == {"1": 1}
    gate.add(0, [2])
    assert gate.unused(0) == {unlinked} and not protected(sampler=gate)


def test_native_eviction_prefers_drawn_attested_cases(store: MemoryBackend, libraries: dict[str, Path]) -> None:
    from nca.retention.eviction import candidates, evict, protected

    replay = NativeReplay(capacity=3, max_cases=24)
    route = replay.route(replay.library(libraries["expert"]))
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    other = store.append(MemoryRecord("case", b"other", "source", 0))
    refs = tuple(store.append(MemoryRecord("case", bytes([2, i, 9, i]), "source", i)) for i in range(20))
    claim = evaluation("old", benchmark(refs), (True,) * len(refs), "lab", records=refs)
    gate.add_attested(store, [claim], {"lab"}, {"old": route}, case_of)
    assert gate.decide({route: replay.current(route)}).accepted
    drawn = gate.drawn(route)
    order = candidates(store, protected(sampler=gate), gate)
    assert order == [*(gate.record(index) for index in drawn), other]
    result = evict(store, order[:-1], sampler=gate)
    assert result.removed == tuple(order[:-1]) and not result.withdrawn
    gate.add(route, drawn)
    assert not gate.drawn(route) and gate.unused(route).isdisjoint(drawn)
    assert gate.decisions == 1


def test_payload_case_preserves_attestation_order_and_skips_indexed_objects(
        store: MemoryBackend, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.memory import _record_codec, indexed_records
    from nca.retention.native import PayloadCase

    replay = NativeReplay(capacity=3, max_cases=3)
    route = replay.route(replay.library(tmp_path / "unused.so"))
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    refs = tuple(store.append(MemoryRecord("case", bytes([i]), "source", i)) for i in (2, 0, 1))
    claim = evaluation("old", benchmark(refs), (True, False, True), "lab", records=refs)
    seen = []

    def convert(payload: bytes) -> tuple[bytes, bytes]:
        seen.append(payload)
        return payload, payload

    monkeypatch.setattr(_record_codec, "record", lambda *args, **kwargs: pytest.fail("full record reconstruction"))
    gate.add_attested(store, [claim], {"lab"}, {"old": route}, PayloadCase(convert))
    assert seen == [bytes([i]) for i in (2, 0, 1)]
    assert tuple(gate.record(i) for i in range(3)) == refs
    assert gate.remaining(route) == 3

    # A repeated attestation has no unread cases, even on a closed channel.
    if isinstance(store, indexed_records.IndexedRecords):
        store.close()
    gate.add_attested(store, [claim], {"lab"}, {"old": route}, PayloadCase(convert))
    assert len(seen) == replay.cases == gate.remaining(route) == 3


@pytest.mark.parametrize(("prior_label", "shared_prefix"), [(b"x", 0), (b"x", 3), (b"before", 2), (b"before", 3)])
def test_attested_batch_matches_scalar_after_existing_case(
        store: MemoryBackend, tmp_path: Path, prior_label: bytes, shared_prefix: int) -> None:
    batch, scalar = (NativeReplay(capacity=3, max_cases=4) for _ in range(2))
    for replay in (batch, scalar):
        library = replay.library(tmp_path / "unused.so")
        replay.retain(replay.route(library), b"before", prior_label, passed=False)
        replay.route(library)
    payloads = (b"a", b"longer", b"bc")
    bits = (True, False, True)
    refs = tuple(store.append(MemoryRecord("case", data, "source", i)) for i, data in enumerate(payloads))
    claim = evaluation("old", benchmark(refs), bits, "lab", records=refs)
    shared = payloads[:shared_prefix]
    batch.retain_attested(store, [claim], {"lab"}, {"old": 1}, lambda record: (
        record.payload, record.payload if record.payload in shared else b"ok"))
    for data, passed in zip(payloads, bits, strict=True):
        scalar.retain(1, data, data if data in shared else b"ok", passed=passed)
    assert batch._retained == scalar._retained
    assert batch._owners == scalar._owners
    assert batch._known == scalar._known
    assert batch._outcomes == scalar._outcomes


def test_native_retained_column_checks_before_publishing_offsets() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    ends = array("q", [-1, -1])
    maximum = 2**63 - 1
    for rows, start in (([b"a"], 0), ([b"a", b""], 0), ([b"a", b"b"], -1), ([b"a", b"b"], maximum - 1)):
        with pytest.raises(episodes.EpisodeError):
            episodes.pack_retained(rows, start, ends)
        assert list(ends) == [-1, -1]
    assert episodes.pack_retained([b"a", b"\x00b"], maximum - 3, ends) == b"a\x00b"
    assert list(ends) == [maximum - 2, maximum]
    assert episodes.pack_retained([], 0, array("q")) == b""
    assert episodes.pack_retained_slice([b"abc", b"d\x00"], 1, maximum, maximum - 3, ends) == b"bc\x00"
    assert list(ends) == [maximum - 1, maximum]
    for first, stop, offset in ((1, 1, 0), (1, 3, 0), (0, 2, maximum - 2)):
        with pytest.raises(episodes.EpisodeError):
            episodes.pack_retained_slice([b"ab", b"c"], first, stop, offset, ends)
        assert list(ends) == [maximum - 1, maximum]


@pytest.mark.parametrize("seed", [0, -19, 2**32 - 1, 2**32, 2**64 - 1, -2**64, 2**97 + 3, -(2**19968 + 7)],
                         ids=lambda seed: f"{seed.bit_length()}-bits")
def test_native_gate_initial_shuffle_state(seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    expected = random.Random(seed).getstate()[1]
    monkeypatch.setattr(random, "Random", lambda *_: pytest.fail("unexpected Python seed initialization"))
    replay = NativeReplay(capacity=1, max_cases=1)
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=seed)
    assert tuple(gate._state) == expected


def test_native_suffix_matches_explicit_admission_with_overlap() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    owners = array("q", [0] * 5 + [1] * 1600)
    state = array("I", random.Random(79).getstate()[1])
    membership = bytearray((len(owners) + 7) // 8)
    for size in (0, 1, 9, 9, 624, 1600):
        explicit = array("q", range(len(owners) - size, len(owners)))
        suffix = array("q", [-1]) * size
        expected_state, expected_membership = state[:], membership[:]
        count = episodes.pool_cases(1, owners, expected_membership, explicit, expected_state)
        assert episodes.pool_suffix(1, owners, membership, suffix, state) == count
        assert suffix[:count] == explicit[:count]
        assert (membership, state) == (expected_membership, expected_state)


def test_native_suffix_rejects_invalid_batches_before_writing() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    owners = array("q", [0, 1, 1])
    initial = array("I", random.Random(7).getstate()[1])
    for length, capacity, state in ((4, 1, initial), (3, 1, initial), (2, 0, initial), (2, 1, initial[:-1])):
        output = array("q", [-1]) * length
        membership = bytearray(capacity)
        before = output[:], membership[:], state[:]
        with pytest.raises(episodes.EpisodeError):
            episodes.pool_suffix(1, owners, membership, output, state)
        assert (output, membership, state) == before


def test_record_withdrawal_after_replay_growth(store: MemoryBackend, tmp_path: Path) -> None:
    replay = NativeReplay(capacity=3, max_cases=9)
    library = replay.library(tmp_path / "unused.so")
    routes = {name: replay.route(library) for name in ("first", "second")}
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    refs = (store.append(MemoryRecord("case", b"\x01xy", "source", 0)),)
    claims = [evaluation(name, benchmark(refs), (True,), "lab", records=refs) for name in routes]
    gate.add_attested(store, claims, {"lab"}, routes, case_of)
    later = replay.route(library)
    added = [replay.retain(later, b"x", b"y", passed=True) for _ in range(7)]
    other = store.append(MemoryRecord("case", b"\x01xy", "source", 1))
    removed = frozenset((*refs, other))
    assert gate.withdraw_records(removed) == {"0": 1, "1": 1}
    assert gate.withdraw_records(removed) == {}
    gate.add(later, added)
    assert gate.unused(later) == frozenset(added)


@pytest.mark.parametrize("incremental", [False, True])
def test_retired_baselines_remain_distinct_across_routes(
        store: MemoryBackend, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, incremental: bool) -> None:
    replay = NativeReplay(capacity=3, max_cases=2)
    library = replay.library(tmp_path / "unused.so")
    routes = {name: replay.route(library) for name in ("first", "second")}
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=3)
    refs = (store.append(MemoryRecord("case", b"\x01xy", "source", 0)),)
    claims = [evaluation(name, benchmark(refs), (passed,), "lab", records=refs)
              for name, passed in zip(routes, (False, True), strict=True)]
    if incremental:
        gate.add_attested(store, claims[:1], {"lab"}, routes, case_of)
        assert replay.cases == 1
    gate.add_attested(store, claims, {"lab"}, routes, case_of)
    assert gate.withdraw_records(frozenset(refs)) == {"0": 1, "1": 1}
    monkeypatch.setattr(gate, "_pool_suffix", lambda *args: pytest.fail("retry entered native pool"))
    gate.add_attested(store, claims, {"lab"}, routes, case_of)
    assert replay.cases == 2 and gate.remaining(0) == gate.remaining(1) == 0
    for name, passed in zip(routes, (True, False), strict=True):
        conflict = evaluation(name, benchmark(refs), (passed,), "lab", records=refs)
        with pytest.raises(ValueError, match="disagree"):
            gate.add_attested(store, [conflict], {"lab"}, routes, case_of)


@pytest.mark.parametrize("scalar_growth", [True, False])
def test_shared_retained_page_detaches_before_growth(
        store: MemoryBackend, libraries: dict[str, Path], scalar_growth: bool) -> None:
    from nca.retention.native import PayloadSlices

    replay = NativeReplay(capacity=8, max_cases=3)
    expert = replay.library(libraries["expert"])
    route = replay.route(expert)
    keys = tuple(store.append(MemoryRecord("case", data, "source", i))
                 for i, data in enumerate((b"a", b"b", b"cde")))
    first = evaluation("first", benchmark(keys[:2]), (True, True), "lab", records=keys[:2])
    replay.retain_attested(store, [first], {"lab"}, {"first": route}, PayloadSlices(slice(None), slice(None)))
    assert replay._retained.inputs is replay._retained.labels
    assert replay._retained.input_ends is replay._retained.label_ends
    assert replay.gate({route: expert}).accepted
    if scalar_growth:
        replay.retain(route, b"cde", b"c", passed=True)
    else:
        last = evaluation("last", benchmark(keys[2:]), (True,), "lab", records=keys[2:])
        replay.retain_attested(store, [last], {"lab"}, {"last": route}, PayloadSlices(slice(None), slice(1)))
    columns = replay._retained
    assert columns.inputs == b"abcde" and columns.input_ends == array("q", [1, 2, 5])
    assert columns.labels == b"abc" and columns.label_ends == array("q", [1, 2, 3])
    assert columns.baseline == b"\x01" * 3
    verdict = replay.gate({route: expert})
    assert verdict.accepted and verdict.cases == 3


def test_retained_slices_across_pages_and_routes(
        store: MemoryBackend, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.memory import IndexedRecords
    from nca.retention.native import PayloadSlices

    replay, scalar = (NativeReplay(capacity=8, max_cases=5) for _ in range(2))
    for target in (replay, scalar):
        library = target.library(tmp_path / "unused.so")
        target.retain(target.route(library), b"prior", b"x", passed=False)
        target.route(library)
    records = [MemoryRecord("case", data, "source", i)
               for i, data in enumerate((b"ab0", b"cd123", b"ef\x00", b"gh45"))]
    refs = tuple(map(store.append, records))
    routes = {"first": 0, "second": 1}
    claims = [evaluation(name, benchmark(keys), (True, False), "lab", records=keys)
              for name, keys in zip(routes, (refs[:2], refs[2:]), strict=True)]
    if isinstance(store, IndexedRecords):
        store = store.store.records(read_effect="read", write_effect="write",
                                    payload_bytes=max(len(item.encode()) for item in records))
        assert [len(page) for page in store.payload_pages(refs)] == [1] * 4
        monkeypatch.setattr(PayloadSlices, "__call__", lambda *_: pytest.fail("per-record conversion"))
        monkeypatch.setattr(IndexedRecords, "payload_pages", lambda *_: pytest.fail("unpacked payload page"))
    replay.retain_attested(store, claims, {"lab"}, routes, PayloadSlices(slice(None, 2), slice(2, None)))
    for index, item in enumerate(records):
        scalar.retain(index // 2, item.payload[:2], item.payload[2:], passed=index % 2 == 0)
    assert replay._retained == scalar._retained
    assert replay._owners == scalar._owners


def test_retained_slices_reject_late_empty_label_before_admission(store: MemoryBackend, tmp_path: Path) -> None:
    from nca.retention.native import PayloadSlices

    replay = NativeReplay(capacity=8, max_cases=2)
    library = replay.library(tmp_path / "unused.so")
    routes = {name: replay.route(library) for name in ("first", "second")}
    gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=2)
    refs = [store.append(MemoryRecord("case", data, "source", i)) for i, data in enumerate((b"ab", b"c"))]
    claims = [evaluation(name, benchmark((key,)), (True,), "lab", records=(key,))
              for name, key in zip(routes, refs, strict=True)]
    with pytest.raises(ValueError, match="input and a label"):
        gate.add_attested(store, claims, {"lab"}, routes, PayloadSlices(slice(None), slice(1, None)))
    assert replay.cases == 0 and not any(gate.knows(route) for route in routes.values())
    gate.add_attested(store, claims, {"lab"}, routes, PayloadSlices(slice(None), slice(None)))
    assert tuple(gate.record(i) for i in range(2)) == tuple(refs)


@pytest.mark.parametrize("part", [slice(-1, None), slice(0, 0), slice(None, None, 2), slice(0, 2**63)])
def test_payload_slice_bounds(part: slice) -> None:
    from nca.retention.native import PayloadSlices

    with pytest.raises(ValueError):
        PayloadSlices(slice(None), part)
