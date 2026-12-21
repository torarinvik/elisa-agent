"""An acquirer testing its candidates in Elisa decides as one testing them through Python, and so does a whole
decision with a native learner (§20.9, §20.22)."""

import os
import random
from collections.abc import Hashable, Sequence
from pathlib import Path
from typing import Any
from unittest.mock import patch

import pytest
from test_native_replay import KINDS, libraries

from nca.abi import Contract, Manifest, Module
from nca.retention.acquisition import CertifiedAcquirer, Ranked
from nca.retention.native import NativeReplay
from nca.retention.native_acquisition import CaseSource, NativeAcquirer
from nca.retention.testing import Examiner, FreshCases

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
__all__ = ["libraries"]
CONTRACT = Contract(("hypothetical-input",), "hypothetical-output")


class Twin:
    """A Python twin of a native test library: ``expert`` echoes the first byte, ``hesitant`` inverts it and
    abstains when the second byte is zero."""

    def __init__(self, kind: str) -> None:
        self.manifest = Manifest(kind, "1", CONTRACT, effects=frozenset())

    def invoke(self, key: bytes) -> bytes | None:
        if self.manifest.module_id.startswith("expert"):
            return key[:1]
        return None if key[1] == 0 else bytes([key[0] ^ 255])


class Native:
    """The native forms of the twins, and one stream for the contract."""

    def __init__(self, libraries: dict[str, Path], stream: FreshCases) -> None:
        self._examiners = {kind: Examiner(libraries[kind], capacity=3) for kind in KINDS}
        self._stream = stream

    def examiner(self, module: Module, contract: Contract) -> Examiner | None:
        return self._examiners[module.manifest.module_id.split("@")[0]]

    def stream(self, contract: Contract) -> FreshCases | None:
        return self._stream


def test_admitted_validation_cases_are_never_decoded_for_training(libraries: dict[str, Path]) -> None:
    decoded = []

    def decode(key: bytes, label: bytes) -> tuple[bytes, bytes]:
        decoded.append(key)
        return key, label

    stream = FreshCases([(bytes([i, 1]), bytes([i])) for i in range(65)], decode)
    candidate = Twin("expert")
    acquire = CertifiedAcquirer(lambda contract, keys, labels: candidate,
                                lambda contract, count: stream.take(count),
                                train=4, stages=(1, 4), tolerance=0.2, confidence=0.05,
                                validation_cases=64, native=Native(libraries, stream))
    assert acquire(CONTRACT) is candidate
    assert acquire.labels == stream.position == 65
    assert decoded == [bytes([0, 1])]


@pytest.mark.parametrize("seed", range(20))
def test_native_tests_admit_as_the_python_tests_do(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    accuracy = generator.choice([1.0, 1.0, 0.995, 0.9])
    cases = []
    for _ in range(generator.choice([60, 400, 3000])):
        input = bytes([generator.randrange(256), generator.choice([0, 255])])
        cases.append((input, input[:1] if generator.random() < accuracy else bytes([input[0] ^ 1])))
    order = generator.sample(KINDS, len(KINDS))
    seen: list[list[Hashable]] = []

    def fit(contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Ranked:
        seen.append(list(zip(keys, labels, strict=True)))
        return Ranked(tuple((lambda kind=kind: Twin(kind)) for kind in order))

    terms = dict(train=16, stages=(4, 16), tolerance=0.2, confidence=0.05,
                 batch_limit=generator.choice([None, 3]), validation_cases=generator.choice([None, 64]))
    outcomes = []
    for native in (False, True):
        stream = FreshCases(cases)
        seen.clear()
        acquire = CertifiedAcquirer(fit, lambda contract, count: stream.take(count) or None, **terms,
                                    native=Native(libraries, stream) if native else None)
        admitted = acquire(CONTRACT)
        outcomes.append((None if admitted is None else admitted.manifest.module_id, acquire.labels,
                         stream.position, [list(examples) for examples in seen],
                         None if admitted is None else acquire.rate(admitted)))
    assert outcomes[0] == outcomes[1]
    assert outcomes[0][1] == outcomes[0][2]


class Turned:
    """The Python twin of the test learner's fitted version: each input's first byte turned by a key."""

    def __init__(self, key: int) -> None:
        self.key = key
        self.manifest = Manifest("hypothetical-turned", "1", CONTRACT, effects=frozenset())

    def invoke(self, input: bytes) -> bytes:
        return bytes([input[0] ^ self.key])


def fitted_twin(contract: Contract, inputs: Sequence[bytes], labels: Sequence[bytes]) -> Turned | None:
    """The Python twin of the test learner's fit: the one key that turns every input into its label."""
    keys = {input[0] ^ label[0] for input, label in zip(inputs, labels, strict=True)}
    return Turned(keys.pop()) if len(keys) == 1 and all(len(label) == 1 for label in labels) else None


def stream_of(generator: random.Random, count: int, key: int, error_rate: float) -> list[tuple[bytes, bytes]]:
    """Cases whose label is the input turned by ``key``, a share of them wrong."""
    cases = []
    for _ in range(count):
        byte = generator.randrange(256)
        wrong = generator.random() < error_rate
        cases.append((bytes([byte, 1]), bytes([byte ^ key ^ (1 if wrong else 0)])))
    return cases


@pytest.mark.parametrize("seed", range(16))
def test_native_decisions_are_the_python_acquirers(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    train, validation = generator.choice([1, 3, 6]), generator.choice([60, 200, 500])
    tolerance, confidence = generator.choice([0.05, 0.1, 0.3]), generator.choice([0.05, 0.2])
    cases = stream_of(generator, generator.randrange(validation, 6 * (train + validation)),
                      generator.randrange(256), generator.choice([0.0, 0.01, 0.05, 0.2]))
    python_stream, native_stream = FreshCases(cases), FreshCases(cases)
    python = CertifiedAcquirer(fitted_twin, lambda contract, count: python_stream.take(count) or None,
                               train=train, tolerance=tolerance, confidence=confidence,
                               validation_cases=validation)
    acquirer = NativeAcquirer(libraries["learner"], train=train, tolerance=tolerance, confidence=confidence,
                              validation_cases=validation, capacity=2)
    for _ in range(8):
        before = python.labels
        module = python(CONTRACT)
        acquired = acquirer(native_stream)
        assert acquired.labels == python.labels - before and native_stream.position == python_stream.position
        assert (acquired.admitted is True) == (module is not None)
        if module is not None:
            assert acquired.parameters == bytes([module.key])
    assert acquirer.decisions == python.decisions and acquirer.labels == python.labels


def test_a_plan_that_certifies_nothing_draws_no_labels(libraries: dict[str, Path]) -> None:
    stream = FreshCases(stream_of(random.Random(1), 64, 7, 0.0))
    acquirer = NativeAcquirer(libraries["learner"], train=2, tolerance=0.01, confidence=0.01, validation_cases=8,
                              capacity=2)
    acquired = acquirer(stream)
    assert acquired.admitted is None and acquired.labels == 0 and stream.position == 0 and acquirer.decisions == 1


def test_an_acquired_version_serves_a_route(libraries: dict[str, Path]) -> None:
    cases = stream_of(random.Random(2), 400, 0, 0.0)
    acquirer = NativeAcquirer(libraries["learner"], train=4, tolerance=0.1, confidence=0.1, validation_cases=200,
                              capacity=2)
    acquired = acquirer(FreshCases(cases))
    assert acquired.admitted and acquired.parameters == b"\x00" and acquired.errors == 0
    replay = NativeReplay(capacity=2, max_cases=16)
    route = replay.route(replay.library(libraries["expert"]))
    for input, label in cases[:16]:
        replay.retain(route, input, label, passed=True)
    version = replay.fitted(replay.learner(libraries["learner"]), acquired.parameters)
    assert replay.gate({route: version}, install=True).accepted and replay.current(route) == version
    recorded = replay.record(range(16))
    assert [recorded.answer(position) for position in range(16)] == [label for _, label in cases[:16]]


def test_a_library_that_is_no_learner_is_refused(libraries: dict[str, Path]) -> None:
    acquirer = NativeAcquirer(libraries["expert"], train=2, tolerance=0.1, confidence=0.1, validation_cases=200,
                              capacity=2)
    with pytest.raises(RuntimeError):
        acquirer(FreshCases(stream_of(random.Random(3), 300, 0, 0.0)))
    with pytest.raises(ValueError):
        NativeAcquirer(libraries["learner"], train=0, tolerance=0.1, confidence=0.1, validation_cases=200,
                       capacity=2)


def source_cases(key: int, first: int, count: int) -> list[tuple[bytes, bytes]]:
    """The Python twin of the test source: case i's input byte mixed from i, its label turned by the key."""
    mixed = [((index * 2654435761) >> 7) & 255 for index in range(first, first + count)]
    return [(bytes([byte, 1]), bytes([byte ^ key])) for byte in mixed]


@pytest.mark.parametrize("seed", range(8))
@pytest.mark.parametrize("resize", [False, True])
def test_a_native_source_decides_as_the_same_cases_packed_in_python(
        libraries: dict[str, Path], seed: int, resize: bool) -> None:
    generator = random.Random(seed)
    key, train, start = generator.randrange(256), generator.choice([1, 3]), generator.randrange(1000)
    settings = bytes([key, 0, 0]) if resize else bytes([key])
    sourced, packed = CaseSource(libraries["source"], settings, start), FreshCases(source_cases(key, start, 4000))
    sourcing = NativeAcquirer(libraries["learner"], train=train, tolerance=0.1, confidence=0.1,
                              validation_cases=200, capacity=2)
    packing = NativeAcquirer(libraries["learner"], train=train, tolerance=0.1, confidence=0.1,
                             validation_cases=200, capacity=2)
    for _ in range(4):
        assert sourcing(sourced) == packing(packed)
        assert sourced.position - start == packed.position


def test_a_source_that_makes_no_cases_is_unavailable(libraries: dict[str, Path]) -> None:
    acquirer = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1, validation_cases=200,
                              capacity=2)
    with pytest.raises(RuntimeError):
        acquirer(CaseSource(libraries["source"], b""))


def test_a_source_that_always_asks_for_more_room_is_unavailable(libraries: dict[str, Path]) -> None:
    acquirer = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1, validation_cases=200,
                              capacity=2)
    with pytest.raises(RuntimeError):
        acquirer(CaseSource(libraries["source"], b"\x01\x02"))


def test_first_decisions_in_one_call_are_each_streams_own(libraries: dict[str, Path]) -> None:
    keys = [3, 0, 200, 77, 255]
    acquirer = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1, validation_cases=200,
                              capacity=2)

    batch = acquirer.first_decisions(libraries["source"], [bytes([key]) for key in keys], room=1)
    assert len(batch) == len(keys) and acquirer.decisions == 0
    for stream, key in enumerate(keys):
        alone = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1, validation_cases=200,
                               capacity=2)
        assert batch.acquired(stream) == alone(CaseSource(libraries["source"], bytes([key])))
        assert batch.levels[stream] == alone.level
        assert batch.acquired(stream).parameters == bytes([key])


@pytest.mark.parametrize("cases, room, drawn", [(8, 1, 0), (200, 0, 2)])
def test_shared_first_decision_rule_preserves_inconclusive_counts(
        libraries: dict[str, Path], cases: int, room: int, drawn: int) -> None:
    acquirer = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1,
                              validation_cases=cases, capacity=2)
    source = libraries["source"]
    assert len(acquirer.first_decisions(source, [], room=room)) == 0
    streams = [b"a", b"b", b"c"]
    batch = acquirer.first_decisions(source, streams, room=room)
    assert len(batch) == len(streams)
    assert acquirer.decisions == acquirer.labels == 0
    for index in range(len(streams)):
        decision = batch.acquired(index)
        assert decision.admitted is None and decision.labels == drawn
        assert decision.parameters is None and decision.calls == 0
        assert batch.levels[index] == batch.levels[0] > 0
        assert batch.counters[7 * index + 6] == batch.counters[6]


def test_prefix_and_later_fits_use_only_their_own_packed_window(libraries: dict[str, Path]) -> None:
    keys = (17, 231)
    stream = FreshCases((bytes([i]) + bytes(i % 5), bytes([i ^ key]))
                        for key in keys for i in range(203))
    acquirer = NativeAcquirer(libraries["learner"], train=3, tolerance=0.1, confidence=0.1,
                              validation_cases=200, capacity=2)
    for index, key in enumerate(keys, 1):
        decision = acquirer(stream)
        assert decision.parameters == bytes([key])
        assert decision.errors == 0 and decision.labels == 203
        assert stream.position == acquirer.labels == index * 203


@pytest.mark.parametrize("sourced", [True, False])
@pytest.mark.parametrize("room", [0, 1, 8])
def test_consecutive_acquisition_matches_scalar_draws(libraries: dict[str, Path], sourced: bool, room: int) -> None:
    def stream() -> CaseSource | FreshCases:
        if sourced:
            return CaseSource(libraries["source"], b"Z", 23)
        return FreshCases(stream_of(random.Random(624), 2731, 90, 0.12))

    def learner() -> NativeAcquirer:
        return NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1,
                              validation_cases=200, batch_limit=13, capacity=2)

    one, many = learner(), learner()
    first, second = stream(), stream()
    assert one(first) == many(second)
    for count in (0, 1, 16, 7):
        batch = many.decide_many(second, count, room=room)
        assert len(batch) == count
        for index in range(count):
            assert batch.acquired(index) == one(first)
            assert batch.levels[index] == one.level
        assert (many.decisions, many.labels, many.level) == (one.decisions, one.labels, one.level)
        assert first.position == second.position


def test_parameter_growth_checks_geometry_before_copying_completed_rows() -> None:
    from nca import native

    kernel = native.load("episodes")
    if kernel is None:
        pytest.skip("native episodes unavailable")
    previous = b"abcdef"
    for count, completed, size in ((0, 0, 12), (3, 4, 12), (4, 1, 12), (3, 2, 11), (3, 1, 6), (3, 1, 3)):
        target = bytearray(b"!" * size)
        with pytest.raises(kernel.EpisodeError):
            kernel.widen_acquisition_parameters(previous, target, count, completed)
        assert target == b"!" * size
    target = bytearray(b"!" * 12)
    kernel.widen_acquisition_parameters(previous, target, 3, 2)
    assert target == b"ab!!cd!!!!!!"
    generator = random.Random(19)
    for width, count, done in ((0, 5, 4), (1, 4096, 4095), (64, 128, 127), (4096, 16, 16)):
        source = generator.randbytes(width * count)
        stride = width + 3
        target = bytearray(stride * count)
        kernel.widen_acquisition_parameters(source, target, count, done)
        assert target == b"".join(source[i * width:(i + 1) * width] + bytes(3)
                                  for i in range(done)) + bytes(stride * (count - done))


def test_growth_after_a_completed_fit_retries_only_the_suffix(libraries: dict[str, Path]) -> None:
    learner = NativeAcquirer(libraries["learner"], train=3, tolerance=0.1, confidence=0.1,
                             validation_cases=200, capacity=2)
    keys = (17, 231, 55)
    stream = FreshCases((bytes([i]), bytes([i ^ key])) for key in keys for i in range(203))
    run = learner._packed_series
    starts: list[tuple[int, int]] = []

    def wider_second_fit(examining: Any, series: dict[str, int], drawing: dict[str, int], cases: Any,
                         parameters: bytearray | memoryview, counters: Any, levels: Any, progress: Any) -> None:
        starts.append((series["index"], drawing["first"]))
        if series["room"] == 1:
            # Run one real decision, then simulate a larger fit request at row two.
            run(examining, series, drawing, cases, memoryview(parameters)[:1], memoryview(counters)[:7],
                memoryview(levels)[:1], progress)
            counters[7], counters[12] = -4, 4
        else:
            run(examining, series, drawing, cases, parameters, counters, levels, progress)

    with patch.object(learner, "_packed_series", wider_second_fit):
        batch = learner.decide_many(stream, 3, room=1)
    assert starts == [(0, 0), (1, 203)]
    assert batch.room == 4
    assert [batch.acquired(i).parameters for i in range(3)] == [bytes([key]) for key in keys]
    assert learner.decisions == 3
    assert learner.labels == stream.position == 609


def test_series_grows_parameter_room_and_keeps_results(libraries: dict[str, Path]) -> None:
    acquirer = NativeAcquirer(libraries["learner"], train=3, tolerance=0.1, confidence=0.1,
                              validation_cases=200, capacity=2)
    keys = (17, 231, 55)
    cases = FreshCases((bytes([i]), bytes([i ^ key])) for key in keys for i in range(203))
    batch = acquirer.decide_many(cases, 3)
    assert batch.room == 1
    assert [batch.acquired(i).parameters for i in range(3)] == [bytes([key]) for key in keys]
    assert acquirer.labels == cases.position == 609
    with pytest.raises(IndexError):
        batch.acquired(-1)
    with pytest.raises(IndexError):
        batch.acquired(3)


@pytest.mark.parametrize("sourced", [True, False])
def test_series_reuses_discovered_width_without_retaining_requested_room(libraries: dict[str, Path], sourced: bool) -> None:
    acquirer = NativeAcquirer(libraries["learner"], train=3, tolerance=0.1, confidence=0.1,
                              validation_cases=200, capacity=2)
    stream = (CaseSource(libraries["source"], b"K") if sourced else
              FreshCases((bytes([i]), bytes([i ^ 75])) for _ in range(6) for i in range(203)))
    first = acquirer.decide_many(stream, 2)
    assert acquirer.decide_many(stream, 2, room=64).room == 64
    entry = "_source_series" if sourced else "_packed_series"
    with patch.object(acquirer, entry, wraps=getattr(acquirer, entry)) as kernel:
        last = acquirer.decide_many(stream, 2)
        kernel.assert_called_once()
    assert first.room == last.room == 1
    assert first.acquired(0).parameters == last.acquired(1).parameters == b"K"
    assert stream.position == acquirer.labels == 6 * 203


def test_series_charges_only_completed_decisions_on_position_overflow(libraries: dict[str, Path]) -> None:
    from nca import native
    kernel = native.load("episodes")
    assert kernel is not None
    acquirer = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1,
                              validation_cases=200, capacity=2)
    stream = CaseSource(libraries["source"], b"K", 2**63 - 1 - 202)
    with pytest.raises(kernel.EpisodeError):
        acquirer.decide_many(stream, 2, room=1)
    assert acquirer.decisions == 1 and acquirer.labels == 202
    assert stream.position == 2**63 - 1 and acquirer.level > 0


def test_source_rows_match_packed_settings_and_prevalidate_offsets(libraries: dict[str, Path]) -> None:
    from array import array

    from nca import native

    acquire = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1,
                             validation_cases=200, capacity=2)
    settings = [b"A", b"B00", b"C"]
    batch = acquire.first_decisions(libraries["source"], settings, room=1)
    kernel = native.load("episodes")
    assert kernel is not None
    counters, levels, parameters = array("q", [-1] * 21), array("d", [-1.] * 3), bytearray(b"???")

    def packed(last: int) -> None:
        kernel.acquire_sourced_many(acquire._examining, dict(acquire._plan, decisions=2), acquire._drawing,
                                    native.library_path(libraries["source"]), b"".join(settings),
                                    array("q", [1, 4, last]), 1, parameters, counters, levels)

    for invalid in (-1, 2, 6):
        with pytest.raises(RuntimeError, match="error code 1"):
            packed(invalid)
        assert parameters == b"???" and list(counters) == [-1] * 21 and list(levels) == [-1.] * 3
    packed(5)
    assert parameters == batch.parameters == b"ABC"
    assert counters == batch.counters and levels == batch.levels


def test_source_position_overflow_preserves_decision_state(libraries: dict[str, Path]) -> None:
    acquire = NativeAcquirer(libraries["learner"], train=2, tolerance=0.1, confidence=0.1,
                             validation_cases=200, capacity=2)
    source = CaseSource(libraries["source"], b"A", 2**63 - 202)
    with pytest.raises(RuntimeError, match="error code 1"):
        acquire(source)
    assert source.position == 2**63 - 202
    assert acquire.decisions == acquire.labels == 0
