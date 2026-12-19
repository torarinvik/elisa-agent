"""Certify and evaluate a frozen native expert on packed labelled cases (§20.22).

Run with ``benchmarks/episode_cpu.py learning.testing:<name> --kernel episodes
--entry <entry>`` and ``PYTHONPATH`` naming the ``benchmarks`` folder, with
``NCA_BENCH_EXPERT`` and ``NCA_BENCH_JUDGE`` naming the test libraries.

``certifying`` (entry ``loss_test``) admits an expert on 4,096 fresh cases
with a positive error cutoff, as an acquisition's final test does.
``evaluating`` (entry ``score``) scores the expert on the same cases and
writes each outcome. Both ask and judge every case in Elisa; the checks
compare the counts with those the cases were made to give. The test expert
and judge answer a case in about 10 ns together, so 4,096 cases are 44 µs of
work a crossing; ``sustained_certifying`` and ``sustained_evaluating`` hand
over four times as many. ``acquiring`` (entry ``loss_test``) is a whole
acquisition decision a run: one ``CertifiedAcquirer`` draws four training
cases, fits, plans a fixed-size test of 16,384 cases and tests its candidate
natively on a packed stream. ``acquiring_fitted`` (entry ``acquire_fitted``,
with ``NCA_BENCH_LEARNER``) is the same decision with a native learner as the
fitter: planning, training, fitting and the test are one Elisa call.
``acquiring_sourced`` (entry ``acquire_sourced``, also set ``NCA_BENCH_SOURCE``)
advances a continuous native case stream with the same training and test sizes.
``acquiring_packed_series`` and ``acquiring_source_series`` take eight consecutive
decisions on one stream with those same per-decision budgets.
``streamed_certifying`` (entry ``loss_tests``) certifies four consecutive windows of
16,384 fresh cases in one call, as a certifier working through a stream does.
"""

from __future__ import annotations

import os
import random
from array import array
from collections.abc import Callable
from pathlib import Path

from nca.abi import Contract, Manifest, Module
from nca.retention.acquisition import CertifiedAcquirer
from nca.retention.native_acquisition import Acquired, AcquisitionBatch, CaseSource, NativeAcquirer
from nca.retention.testing import Examiner, FreshCases, LabelledCases

CASES, WRONG, CUTOFF, SCALE = 4096, 37, 64, 4
Checked = tuple[Callable[[], int], Callable[[], None]]


def _cases(count: int) -> list[tuple[bytes, bytes]]:
    """Cases of which an echoing expert gets ``WRONG`` wrong."""
    rng = random.Random(0)
    wrong = set(rng.sample(range(count), WRONG))
    cases = []
    for index in range(count):
        byte = rng.randrange(256)
        cases.append((bytes([byte, 1]), bytes([byte ^ 1 if index in wrong else byte])))
    return cases


def _examiner() -> Examiner:
    """An echoing expert and a judge of first bytes."""
    return Examiner(Path(os.environ["NCA_BENCH_EXPERT"]), capacity=2, judge=Path(os.environ["NCA_BENCH_JUDGE"]))


def _setting(count: int) -> tuple[Examiner, LabelledCases]:
    return _examiner(), LabelledCases(_cases(count))


def certifying(count: int = CASES) -> Checked:
    """One fresh loss test of ``count`` cases a run."""
    examiner, fresh = _setting(count)
    latest = [examiner.test(fresh, cases=count, max_errors=CUTOFF)]

    def run() -> int:
        latest[0] = examiner.test(fresh, cases=count, max_errors=CUTOFF)
        return count

    def check() -> None:
        if latest[0] != (True, count, count, WRONG, 2 * count):
            raise RuntimeError("the test did not admit the expert on the counts its cases give")

    return run, check


def evaluating(count: int = CASES) -> Checked:
    """One scoring of ``count`` cases a run, into reused outcomes."""
    examiner, labelled = _setting(count)
    outcomes = bytearray(count)
    latest = [examiner.score(labelled, outcomes)]

    def run() -> int:
        latest[0] = examiner.score(labelled, outcomes)
        return count

    def check() -> None:
        scored = latest[0]
        if scored[:4] != (count - WRONG, WRONG, 0, 2 * count) or sum(scored.outcomes) != count - WRONG:
            raise RuntimeError("the scoring miscounted its cases")

    return run, check


def sustained_certifying() -> Checked:
    """One fresh loss test of 16,384 cases a run."""
    return certifying(SCALE * CASES)


def streamed_certifying(tests: int = SCALE) -> Checked:
    """Loss tests of 16,384 cases on ``tests`` consecutive windows of one fresh stream, one call a run."""
    count = SCALE * CASES
    examiner, fresh = _setting(tests * count)
    firsts = array("q", range(0, tests * count, count))
    expected = [value for first in firsts
                for value in examiner.test(fresh, cases=count, max_errors=CUTOFF, first=first)]
    counters = array("q", [0]) * (5 * tests)

    def run() -> int:
        examiner.test_many(fresh, firsts, cases=count, max_errors=CUTOFF, counters=counters)
        return tests * count

    def check() -> None:
        found = [value for index in range(tests) for value in
                 (Examiner.verdict(counters[5 * index]), *counters[5 * index + 1:5 * index + 5])]
        if found != expected:
            raise RuntimeError("the streamed tests differ from the same tests one at a time")

    return run, check


def streamed_evaluating(windows: int = SCALE) -> Checked:
    """Scorings of 16,384 cases on ``windows`` consecutive windows of one labelled set, one call a run."""
    count = SCALE * CASES
    examiner, labelled = _setting(windows * count)
    firsts = array("q", range(0, windows * count, count))
    whole = examiner.score(labelled, bytearray(windows * count))
    expected_outcomes = bytes(whole.outcomes)
    outcomes, counters = bytearray(windows * count), array("q", [0]) * (4 * windows)

    def run() -> int:
        examiner.score_windows(labelled, firsts, cases=count, outcomes=outcomes, counters=counters)
        return windows * count

    def check() -> None:
        totals = [sum(counters[4 * window + place] for window in range(windows)) for place in range(4)]
        if totals != [whole.right, whole.wrong, whole.abstained, whole.calls] or bytes(outcomes) != expected_outcomes:
            raise RuntimeError("the windowed scorings differ from one scoring of every case")

    return run, check


def sustained_evaluating() -> Checked:
    """One scoring of 16,384 cases a run."""
    return evaluating(SCALE * CASES)


class _Candidate:
    """The echoing expert as an acquirer sees it."""

    def __init__(self, contract: Contract) -> None:
        self.manifest = Manifest("hypothetical-echo", "1", contract, effects=frozenset())

    def invoke(self, key: bytes) -> bytes:
        return key[:1]


class _Native:
    def __init__(self, stream: FreshCases) -> None:
        self._examiner, self._stream = _examiner(), stream

    def examiner(self, module: Module, contract: Contract) -> Examiner | None:
        return self._examiner

    def stream(self, contract: Contract) -> FreshCases | None:
        return self._stream


def acquiring() -> Checked:
    """One acquisition decision a run: four training cases, a fit and a native test of 16,384 fresh cases."""
    train, tested = 4, SCALE * CASES
    contract = Contract(("hypothetical-input",), "hypothetical-output")
    stream = FreshCases(_cases(train + tested))
    candidate = _Candidate(contract)
    latest: list[Module | None] = [None]
    labels = [0]
    acquire = CertifiedAcquirer(lambda contract, keys, values: candidate,
                                lambda contract, count: stream.take(count) or None, train=train,
                                tolerance=0.01, confidence=0.05, validation_cases=tested,
                                native=_Native(stream))

    def run() -> int:
        # Each decision gets the stream afresh; its share of the confidence shrinks with its index.
        stream.position = 0
        before = acquire.labels
        latest[0] = acquire(contract)
        labels[0] = acquire.labels - before
        return tested

    def check() -> None:
        if latest[0] is not candidate or labels[0] != train + tested or len(stream) != 0:
            raise RuntimeError("the acquirer did not admit its candidate on every fresh case")

    return run, check


def acquiring_fitted() -> Checked:
    """One acquisition decision a run with a native learner: four training cases, a fit and a test of 16,384 fresh
    cases in one Elisa call."""
    train, tested = 4, SCALE * CASES
    return _native_decisions(FreshCases(_cases(train + tested)), train, tested, WRONG, bytes([0]))


def acquiring_sourced() -> Checked:
    """Fit and certify successive decisions on cases generated by the native source."""
    key = bytes([73])
    return _native_decisions(CaseSource(Path(os.environ["NCA_BENCH_SOURCE"]), key), 4, SCALE * CASES, 0, key)


def _native_decisions(stream: FreshCases | CaseSource, train: int, tested: int,
                      errors: int, parameters: bytes) -> Checked:
    acquire = NativeAcquirer(Path(os.environ["NCA_BENCH_LEARNER"]), train=train, tolerance=0.01, confidence=0.05,
                             validation_cases=tested, capacity=2, judge=Path(os.environ["NCA_BENCH_JUDGE"]))
    latest: list[Acquired | None] = [None]

    def run() -> int:
        if isinstance(stream, FreshCases):
            stream.position = 0
        latest[0] = acquire(stream)
        return tested

    def check() -> None:
        labels = train + tested
        position = labels if isinstance(stream, FreshCases) else labels * acquire.decisions
        if (latest[0] != Acquired(True, labels, errors, 2 * tested, parameters)
                or stream.position != position or acquire.labels != labels * acquire.decisions):
            raise RuntimeError("native acquisition disagreed with the expected fit, test or stream position")

    return run, check


def acquiring_source_rows() -> Checked:
    """Certify independent first decisions with separate borrowed settings."""
    source = Path(os.environ["NCA_BENCH_SOURCE"])
    acquire = NativeAcquirer(Path(os.environ["NCA_BENCH_LEARNER"]), train=4, tolerance=0.01, confidence=0.05,
                             validation_cases=CASES, capacity=2, judge=Path(os.environ["NCA_BENCH_JUDGE"]))
    settings = tuple(bytes([key]) for key in range(16))
    latest: AcquisitionBatch | None = None

    def run() -> int:
        nonlocal latest
        latest = acquire.first_decisions(source, settings, room=1)
        return len(settings) * CASES

    def check() -> None:
        if latest is None or len(latest) != len(settings) or acquire.decisions or acquire.labels:
            raise RuntimeError("independent acquisitions changed the decision schedule")
        for index, key in enumerate(settings):
            if latest.acquired(index) != Acquired(True, CASES + 4, 0, 2 * CASES, key):
                raise RuntimeError("independent acquisition disagreed with the expected fit or test")

    return run, check


def acquiring_packed_series() -> Checked:
    """Fit eight consecutive windows on one packed stream."""
    return _series(FreshCases(_cases(4 + SCALE * CASES) * 8), WRONG, b"\x00")


def acquiring_source_series() -> Checked:
    """Fit eight successive decisions without resetting the native source."""
    key = bytes([73])
    return _series(CaseSource(Path(os.environ["NCA_BENCH_SOURCE"]), key), 0, key)


def _series(stream: FreshCases | CaseSource, errors: int, parameters: bytes) -> Checked:
    tested = SCALE * CASES
    acquire = NativeAcquirer(Path(os.environ["NCA_BENCH_LEARNER"]), train=4, tolerance=0.01, confidence=0.05,
                             validation_cases=tested, capacity=2, judge=Path(os.environ["NCA_BENCH_JUDGE"]))
    latest: AcquisitionBatch | None = None

    def run() -> int:
        nonlocal latest
        if isinstance(stream, FreshCases):
            stream.position = 0
        latest = acquire.decide_many(stream, 8)
        return tested * 8

    def check() -> None:
        labels = 4 + tested
        position = labels * (8 if isinstance(stream, FreshCases) else acquire.decisions)
        expected = Acquired(True, labels, errors, 2 * tested, parameters)
        if (latest is None or len(latest) != 8 or any(latest.acquired(i) != expected for i in range(8))
                or stream.position != position or acquire.labels != labels * acquire.decisions
                or acquire.level != latest.levels[-1]):
            raise RuntimeError("consecutive acquisition changed a fit, charge or stream position")

    return run, check


def history_replay(*, warm: bool = False, batched: bool = False) -> Checked:
    """Measure cold index reconstruction or a pass through all previously indexed keys."""
    from tempfile import TemporaryDirectory

    from nca.effects import expert_scope
    from nca.memory import IndexedStore, MemoryRecord
    from nca.retention.history import AcquisitionHistory

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "history")
    store.create_channels(1, 1, capacity_bytes=1_000_000)
    channel = store.records(read_effect="read", write_effect="write")
    records = [
        MemoryRecord("entry" if index % 2 == 0 else "other",
                     b'{"kind":"refusal","key":"' + bytes([index]).hex().encode() + b'"}',
                     "host" if index % 8 < 2 else "other", index)
        for index in range(256)
    ]
    expected = [(bytes([i]), records[i].ref) for i in range(0, len(records), 8)]
    keys = tuple(key for key, _ in expected)
    with expert_scope(frozenset({"write"})):
        channel.append_many(records)
    history: AcquisitionHistory
    refused: bool

    def run() -> int:
        nonlocal history, refused
        history = AcquisitionHistory(channel, context="scope", type_id="entry", producer="host", entries=len(records))
        with expert_scope(frozenset({"read"})):
            refused = not all(history.refused_many(keys)) if batched else history.refused(b"missing")
        if history._compatibility_reads:
            raise RuntimeError("history replay used Python JSON decoding")
        return len(records)

    def check() -> None:
        if refused or history._cursor != len(records) or list(history._index.items()) != expected:
            raise RuntimeError(f"incorrect scoped history at {directory.name}")

    if not warm:
        return run, check

    # Construct the warm index through the same initial scan for both timed lookup APIs.
    history = AcquisitionHistory(channel, context="scope", type_id="entry", producer="host", entries=len(records))
    with expert_scope(frozenset({"read"})):
        refused = history.refused(b"missing")
    check()

    def hits() -> int:
        with expert_scope(frozenset({"read"})):
            if batched:
                if not all(history.refused_many(keys)):
                    raise RuntimeError("retained refusal missing")
            else:
                for key in keys:
                    if not history.refused(key):
                        raise RuntimeError("retained refusal missing")
        if history._compatibility_reads:
            raise RuntimeError("history hit used Python JSON decoding")
        return len(expected)

    return hits, check


def history_hits() -> Checked:
    return history_replay(warm=True)


def batched_history_hits() -> Checked:
    return history_replay(warm=True, batched=True)


def dirty_history_hits() -> Checked:
    return history_replay(batched=True)
