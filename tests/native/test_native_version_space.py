"""A version space of native experts keeps, answers and asks as the Python one does."""

import os
import random
from collections.abc import Callable
from pathlib import Path

import pytest
from test_native_replay import KINDS, libraries

from nca.learning.behaviour_table import BehaviourTable
from nca.learning.version_space import NativeVersionSpace, VersionSpace
from nca.retention.testing import LabelledCases
from nca.runtime import UnresolvedRequest

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")
__all__ = ["libraries"]
CONFIDENCE = 0.4


def twin(kind: str) -> Callable[[bytes], bytes]:
    """A Python twin of a test library: ``expert`` echoes the first byte; ``hesitant`` inverts it as sure as the
    second byte says and abstains when that is too unsure."""
    def predict(input: bytes) -> bytes:
        if kind == "expert":
            return input[:1]
        if input[1] == 0 or input[1] / 255.0 < CONFIDENCE:
            raise UnresolvedRequest("too unsure")
        return bytes([input[0] ^ 255])
    return predict


def family(libraries: dict[str, Path], generator: random.Random) -> list[str]:
    return [generator.choice(KINDS) for _ in range(generator.randint(1, 6))]


def case(generator: random.Random) -> bytes:
    return bytes([generator.randrange(256), generator.choice([0, 50, 200, 255])])


def spaces(libraries: dict[str, Path], seed: int) -> tuple[NativeVersionSpace | None, VersionSpace[bytes, bytes] | None,
                                                               random.Random]:
    """The same random family fitted to the same random observations both ways; ``None`` where none is consistent."""
    generator = random.Random(seed)
    kinds = family(libraries, generator)
    truth = twin(generator.choice(KINDS))
    observations = []
    for _ in range(generator.randint(1, 4)):
        input = case(generator)
        try:
            observations.append((input, truth(input) if generator.random() < 0.9 else b"?"))
        except UnresolvedRequest:
            observations.append((input, b"?"))
    reference: VersionSpace[bytes, bytes] | None
    try:
        reference = VersionSpace([twin(kind) for kind in kinds], observations, max_candidates=len(kinds))
    except ValueError:
        reference = None
    try:
        fitted = NativeVersionSpace([libraries[kind] for kind in kinds], LabelledCases(observations), capacity=3,
                                    confidence=CONFIDENCE, max_candidates=len(kinds))
    except ValueError:
        assert reference is None
        return None, None, generator
    assert reference is not None
    assert fitted.hypothesis_count == reference.hypothesis_count
    assert fitted.fit_evaluations == reference.fit_evaluations
    return fitted, reference, generator


@pytest.mark.parametrize("seed", range(200))
def test_fits_answers_and_asks_as_the_python_version_space(libraries: dict[str, Path], seed: int) -> None:
    fitted, reference, generator = spaces(libraries, seed)
    if fitted is None or reference is None:
        return
    for _ in range(6):
        input = case(generator)
        try:
            expected: bytes | None = reference.predict(input)
        except UnresolvedRequest:
            expected = None
        try:
            answer: bytes | None = fitted.predict(input)
        except UnresolvedRequest:
            answer = None
        assert answer == expected
        assert fitted.prediction_evaluations == reference.prediction_evaluations
    questions = [case(generator) for _ in range(generator.randint(0, 5))]
    try:
        wanted: int | None | str = reference.choose_disagreement(questions, max_inputs=8)
    except UnresolvedRequest:
        wanted = "refused"
    try:
        chosen: int | None | str = fitted.choose_disagreement(questions, max_inputs=8)
    except UnresolvedRequest:
        chosen = "refused"
    assert chosen == wanted
    if wanted != "refused":
        assert fitted.prediction_evaluations == reference.prediction_evaluations


def test_a_batch_answers_each_case_as_one_at_a_time(libraries: dict[str, Path]) -> None:
    from array import array
    from itertools import accumulate

    generator = random.Random(5)
    space = NativeVersionSpace([libraries["expert"], libraries["hesitant"], libraries["expert"]],
                               LabelledCases([(b"\x07\x00", b"\x07")]), capacity=3, max_candidates=3)
    assert space.kept == (0, 2)
    inputs = [case(generator) for _ in range(40)]
    outputs, lengths = bytearray(3 * len(inputs)), array("q", bytes(8 * len(inputs)))
    assert space.predict_into(b"".join(inputs), array("q", accumulate(map(len, inputs))), outputs, lengths) == 40
    assert [bytes(outputs[3 * index:3 * index + lengths[index]]) for index in range(40)] == [
        space.predict(input) for input in inputs]


def test_refining_keeps_the_space_when_nothing_would_stay(libraries: dict[str, Path]) -> None:
    space = NativeVersionSpace([libraries["expert"], libraries["hesitant"]], LabelledCases([(b"\x00\xff", b"\x00")]),
                               capacity=3, max_candidates=2)
    assert space.kept == (0,)
    with pytest.raises(ValueError):
        space.refine(LabelledCases([(b"\x01\xff", b"\x09")]))
    assert space.kept == (0,) and space.predict(b"\x05\x01") == b"\x05"


@pytest.mark.parametrize("seed", range(100))
def test_classes_and_narrowing_follow_the_behaviour_table(libraries: dict[str, Path], seed: int) -> None:
    generator = random.Random(1000 + seed)
    kinds = family(libraries, generator)
    pool = [case(generator) for _ in range(generator.randint(1, 4))]
    abstained = object()

    def run(index: int, input: bytes) -> object:
        try:
            return twin(kinds[index])(input)
        except UnresolvedRequest:
            return abstained

    table: BehaviourTable[int] = BehaviourTable(pool, key=lambda output: output if isinstance(output, bytes) else None)
    for index in range(len(kinds)):
        table.add(index, [run(index, input) for input in pool])
    native = NativeVersionSpace([libraries[kind] for kind in kinds], None, capacity=3, confidence=CONFIDENCE,
                                max_candidates=len(kinds))
    classes = native.keep_classes(pool)
    assert native.kept == tuple(table.hypotheses)
    assert all(classes[classes[index]] == classes[index] for index in range(len(kinds)))
    truth = twin(generator.choice(KINDS))
    goal = []
    for _ in range(generator.randint(0, 5)):
        input = case(generator)
        try:
            goal.append((input, truth(input)))
        except UnresolvedRequest:
            goal.append((input, b"?"))
    expected = table.narrow(goal, run)
    assert native.narrow(LabelledCases(goal)) == expected
    assert native.kept == tuple(table.hypotheses)
