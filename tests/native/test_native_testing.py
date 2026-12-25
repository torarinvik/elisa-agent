"""Native loss tests and scoring decide as the Python reference does (§20.22)."""

import os
import random
from array import array
from pathlib import Path

import pytest
from test_native_replay import KINDS, libraries, right

from nca import native
from nca.retention.certification import loss_test
from nca.retention.testing import Examiner, LabelledCases

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
__all__ = ["libraries"]
Case = tuple[bytes, bytes]


def drawn_cases(generator: random.Random, count: int, accuracy: float) -> list[Case]:
    """Cases the echoing expert answers rightly with the given chance, and the hesitant one sometimes abstains on."""
    cases = []
    for _ in range(count):
        input = bytes([generator.randrange(256), generator.choice([0, 90, 255])])
        kept = generator.random() < accuracy
        cases.append((input, bytes([input[0] if kept else input[0] ^ generator.choice([1, 255])])))
    return cases


@pytest.mark.parametrize("seed", range(24))
def test_loss_test_matches_the_python_reference(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    kind, judged = generator.choice(KINDS), generator.random() < 0.5
    confidence = generator.choice([0.0, 0.3, 0.7])
    examiner = Examiner(libraries[kind], capacity=3, confidence=confidence,
                        judge=libraries["judge"] if judged else None)
    for _ in range(12):
        needed = generator.randint(1, 40)
        pool = drawn_cases(generator, generator.randint(0, 60), generator.choice([1.0, 0.97, 0.8]))
        max_errors = generator.randrange(min(needed, 4))
        batch_limit = generator.choice([None, 1, 3, 8])
        retain = generator.randrange(12)
        served = 0

        def sample(count: int) -> list[Case] | None:
            nonlocal served
            held = pool[served:served + count]
            served += len(held)
            return held or None

        expected = loss_test(sample, lambda case: right(kind, judged, case, confidence), cases=needed,
                             max_errors=max_errors, batch_limit=batch_limit, retain=retain)
        actual = examiner.test(LabelledCases(pool), cases=needed, max_errors=max_errors, batch_limit=batch_limit)
        assert (actual.passed, actual.drawn, actual.errors) == (expected.passed, expected.drawn, expected.errors)
        assert tuple(pool[:min(retain, actual.whole)]) == expected.retained


@pytest.mark.parametrize("seed", range(8))
def test_many_loss_tests_in_one_call_match_tests_one_at_a_time(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    kind, judged = generator.choice(KINDS), generator.random() < 0.5
    examiner = Examiner(libraries[kind], capacity=3, confidence=generator.choice([0.0, 0.7]),
                        judge=libraries["judge"] if judged else None)
    fresh = LabelledCases(drawn_cases(generator, 80, generator.choice([1.0, 0.9])))
    needed, max_errors, batch_limit = generator.randint(1, 30), generator.randrange(3), generator.choice([None, 4])
    max_errors = min(max_errors, needed - 1)
    firsts = array("q", sorted(generator.randrange(81) for _ in range(6)))
    counters = examiner.test_many(fresh, firsts, cases=needed, max_errors=max_errors, batch_limit=batch_limit)
    for index, first in enumerate(firsts):
        one = examiner.test(fresh, cases=needed, max_errors=max_errors, batch_limit=batch_limit, first=first)
        verdict, drawn, whole, errors, calls = counters[5 * index:5 * index + 5]
        assert (Examiner.verdict(verdict), drawn, whole, errors, calls) == one


def test_windows_keep_their_judge_and_skip_abstentions(libraries: dict[str, Path]) -> None:
    # Only the library judge accepts a longer label with the same first byte.
    cases = LabelledCases([(b"\x00\xff", b"\xff!"), (b"\x01\x00", b"x"),
                           (b"\x02\xff", b"\xfd"), (b"\x03\xff", b"x")])
    exact = Examiner(libraries["hesitant"], capacity=2)
    external = Examiner(libraries["hesitant"], capacity=2, judge=libraries["judge"])
    for examiner in (exact, external, exact):
        judged = examiner is external
        outcomes = bytearray(4)
        counters = examiner.score_windows(cases, array("q", [2, 0]), cases=2, outcomes=outcomes)
        assert list(outcomes) == [int(judged), 2, 1, 0]
        assert list(counters) == [1, 1, 0, 4 if judged else 2, int(judged), int(not judged), 1, 3 if judged else 2]
        assert examiner.test(cases, cases=4, max_errors=3)[-1] == (7 if judged else 4)


def test_windows_keep_their_libraries_open_until_the_last(libraries: dict[str, Path]) -> None:
    examiner = Examiner(libraries["hesitant"], capacity=2, judge=libraries["judge"])
    cases = LabelledCases([(bytes([value, 255]), bytes([value ^ 255])) for value in range(4)])
    native.keep_libraries(0)
    try:
        counters = examiner.score_windows(cases, array("q", [0, 1, 2]), cases=2, outcomes=bytearray(4))
        assert native.keep_libraries(0) == 0
    finally:
        native.keep_libraries(64)
    assert [sum(counters[4 * window:4 * window + 3]) for window in range(3)] == [2, 2, 2]


def test_scoring_counts_every_case_and_tests_refuse_broken_terms(libraries: dict[str, Path]) -> None:
    generator = random.Random(7)
    pool = drawn_cases(generator, 200, 0.8)
    for kind in KINDS:
        examiner = Examiner(libraries[kind], capacity=3, confidence=0.3, judge=libraries["judge"])
        scored = examiner.score(LabelledCases(pool))
        abstains = [kind == "hesitant" and case[0][1] / 255.0 < 0.3 for case in pool]
        rights = [right(kind, True, case, 0.3) for case in pool]
        assert list(scored.outcomes) == [2 if quiet else int(correct)
                                         for quiet, correct in zip(abstains, rights, strict=True)]
        assert (scored.right, scored.abstained) == (sum(rights), sum(abstains))
        assert scored.right + scored.wrong + scored.abstained == len(pool)
        assert scored.calls == 2 * len(pool) - scored.abstained
    examiner = Examiner(libraries["expert"], capacity=3)
    assert examiner.test(LabelledCases([]), cases=1) == (None, 0, 0, 0, 0)
    with pytest.raises(ValueError):
        examiner.test(LabelledCases(pool), cases=3, max_errors=3)
    with pytest.raises(ValueError):
        LabelledCases([(b"", b"x")])
    with pytest.raises(RuntimeError):
        Examiner(libraries["judge"], capacity=3).score(LabelledCases(pool))
    # The echoing expert refuses an input longer than its answer may be: a broken contract, not an error counted.
    with pytest.raises(RuntimeError):
        Examiner(libraries["expert"], capacity=1).test(LabelledCases([(b"abc", b"a")]), cases=1)


@pytest.mark.parametrize("part", ["input_ends", "label_ends"])
@pytest.mark.parametrize("ends", [[0, 2], [1, 1], [2, 2]])
def test_an_empty_case_is_refused_before_an_expert_is_asked(libraries: dict[str, Path], part: str, ends: list[int]) -> None:
    examiner = Examiner(libraries["expert"], capacity=2)
    cases = LabelledCases([(b"a", b"a"), (b"b", b"b")])
    cases._record[part] = array("q", ends)
    outcomes = bytearray(b"\x07\x07")
    with pytest.raises(RuntimeError, match="InvalidObservation"):
        examiner.test(cases, cases=1)
    with pytest.raises(RuntimeError, match="InvalidObservation"):
        examiner.score_windows(cases, array("q", [0]), cases=1, outcomes=outcomes)
    assert outcomes == b"\x07\x07"


@pytest.mark.parametrize("seed", range(8))
def test_scoring_windows_in_one_call_matches_scoring_each_window(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(seed)
    kind, judged = generator.choice(KINDS), generator.random() < 0.5
    examiner = Examiner(libraries[kind], capacity=3, confidence=generator.choice([0.0, 0.7]),
                        judge=libraries["judge"] if judged else None)
    pool = drawn_cases(generator, 90, generator.choice([1.0, 0.8]))
    count = generator.randint(1, 30)
    firsts = array("q", sorted(generator.randrange(91 - count) for _ in range(5)))
    outcomes = bytearray(len(pool))
    counters = examiner.score_windows(LabelledCases(pool), firsts, cases=count, outcomes=outcomes)
    for index, first in enumerate(firsts):
        alone = examiner.score(LabelledCases(pool[first:first + count]))
        assert tuple(counters[4 * index:4 * index + 4]) == alone[:4]
        assert outcomes[first:first + count] == alone.outcomes
    with pytest.raises(RuntimeError):
        examiner.score_windows(LabelledCases(pool), array("q", [90]), cases=count, outcomes=bytearray(len(pool)))


@pytest.mark.parametrize("invalid", [-1, 2, 2**63 - 1])
def test_invalid_last_window_preserves_all_buffers(libraries: dict[str, Path], invalid: int) -> None:
    examiner = Examiner(libraries["expert"], capacity=2)
    cases = LabelledCases([(b"a", b"a"), (b"b", b"b")])
    outcomes = bytearray(b"??")
    counters = array("q", [-1] * 8)
    with pytest.raises(RuntimeError, match="error code 1"):
        examiner.score_windows(cases, array("q", [0, invalid]), cases=2, outcomes=outcomes, counters=counters)
    assert outcomes == b"??"
    assert list(counters) == [-1] * 8
