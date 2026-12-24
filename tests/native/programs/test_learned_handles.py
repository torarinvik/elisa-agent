"""Python's handles on learned programs and models say what Elisa learned, and keep and run it (§20.22, §36, §45.6)."""
from __future__ import annotations

import pickle
from pathlib import Path

import pytest
from test_learned_programs import BOX, SUM, TURN, folder

from nca import native
from nca.learning.learned import (
    Curve,
    Decisions,
    Directions,
    Intervals,
    LearnedModel,
    LearnedProgram,
    LibraryKernel,
    Line,
    Map,
    Products,
    Prototypes,
    Table,
    numbers,
    read_numbers,
)

pytestmark = pytest.mark.skipif(native.load("learned") is None, reason="the learned kernel is not built")
POINT, SIDE = "example.point", "example.side"


def points(count: int) -> list[tuple[float, float]]:
    return [((case * 37 + 7) % 199 / 100 - 1, (case * 91 + 7) % 199 / 100 - 1) for case in range(count)]


def sided(count: int) -> list[tuple[bytes, bytes]]:
    return [(numbers(x, y), b"L" if x + 2 * y < 0.31 else b"R") for x, y in points(count)]


def decisions() -> Decisions:
    return Decisions(60, 0.15, 0.1, validation_cases=200)


def test_a_model_is_learned_and_kept() -> None:
    made = decisions()
    model = LearnedModel.learn(POINT, SIDE, sided(600), [Prototypes(6, 3), Directions(1)], made)
    assert model is not None and model.confidence == 0.85 and made.refused is None
    assert made.position == made.labels > 60 and made.decisions == 1
    again = pickle.loads(pickle.dumps(model))
    assert again.image == model.image and again(numbers(-0.9, -0.8)) == b"L" and again(b"odd") is None


def test_decisions_go_on_from_what_was_saved_and_refuse_what_is_wrong() -> None:
    made = decisions()
    turned = [(value, answer if case < 61 else b"LR"[answer == b"L":][:1]) for case, (value, answer) in enumerate(sided(600))]
    assert LearnedModel.learn(POINT, SIDE, turned, [Directions(1)], made) is None and made.refused == 5
    again = pickle.loads(pickle.dumps(made))
    assert (again.decisions, again.labels, again.position) == (made.decisions, made.labels, made.position)
    with pytest.raises(ValueError):
        Decisions([10, 5], 0.1, 0.1)
    with pytest.raises(ValueError):
        LearnedModel(b"no model")


def test_every_learner_offers_what_its_cases_say() -> None:
    near = [(numbers(x, y), b"n" if x * x + y * y < 0.5 else b"f") for x, y in points(300)]
    assert LearnedModel.fit(POINT, SIDE, near, [Directions(1), Products(2, 20, 1)])[0].confidence > 0.9
    signs = [(numbers(x), b"-" if x < 0 else b"+") for x, _ in points(50)]
    assert LearnedModel.fit(POINT, SIDE, signs, [Intervals(2)])[0](numbers(-0.5)) == b"-"
    table = LearnedModel.fit(POINT, SIDE, [(b"a", b"x"), (b"b", b"y"), (b"c", b"x")], [Table()])[0]
    assert [table(value) for value in (b"a", b"b", b"new")] == [b"x", b"y", b"x"]

    def said(learner: Line | Map | Curve, cases: list[tuple[bytes, bytes]], value: bytes) -> tuple[float, ...]:
        answer = LearnedModel.fit(POINT, SIDE, cases, [learner], within=1e-6)[0](value)
        assert answer is not None
        return read_numbers(answer)

    line = [(numbers(x), numbers(2 * x + 1)) for x, _ in points(30)]
    assert said(Line(), line, numbers(3)) == pytest.approx((7,))
    image = [(numbers(x, y), numbers(x - y, 3 * y + 1)) for x, y in points(30)]
    assert said(Map(), image, numbers(2, 1)) == pytest.approx((1, 4))
    product = [(numbers(x, y), numbers(4 * x * y - 1)) for x, y in points(60)]
    assert said(Curve(2, 20, 1e-6), product, numbers(2, 1)) == pytest.approx((7,))


def test_a_program_is_learned_kept_and_run_by_a_kernel(tmp_path: Path) -> None:
    libraries = folder(tmp_path / "experts", [(SUM, ""), (TURN, ""), (BOX, "")])
    kernel = LibraryKernel()
    for library in sorted(libraries.glob("*.so")):
        kernel.install_library(library)
    byte, boxed = "example.byte", "box[example.byte]"
    drawn = [((case * 37 + 5) % 256, (case * 91 + 14) % 256) for case in range(400)]
    cases = [((bytes([first]), bytes([second])), bytes([(first + (second ^ 1)) % 256])) for first, second in drawn]
    made = Decisions(6, 0.1, 0.1)
    program = kernel.learn([byte, byte], boxed, cases, made)
    assert program is not None and made.position == made.labels
    again = pickle.loads(pickle.dumps(program))
    assert isinstance(again, LearnedProgram)
    assert (again.inputs, again.output) == ((byte, byte), boxed)
    assert sorted(again.experts) == ["example.box@1", "example.sum@1", "example.turn@1"]
    installed = kernel.install(again, "example.learned")
    assert kernel.ask(installed, b"\x09", b"\x04").value == b"\x0e"
    # By its type alone a goal gets the cheapest plan, which only boxes the first value.
    given = [(byte, b"\x09"), (byte, b"\x04")]
    assert kernel.answer(given, boxed).value == b"\x09"
    refusal = native.required("learned").LearnedRefusal
    with pytest.raises(refusal):
        kernel.answer(given, boxed, calls=0)
    with pytest.raises(refusal):
        kernel.ask(installed, b"\x09", b"\x04", calls=1)
    with pytest.raises(refusal):
        kernel.ask(installed, b"\x09")
    with pytest.raises(refusal):
        kernel.answer(given, "example.other")
