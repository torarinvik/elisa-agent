"""Programs and models of values that Elisa learns from examples, as handles for Python (THEORY §20.22, §36, §45.6).

A ``LibraryKernel`` holds experts in libraries, finds plans for goals and runs them, all in Elisa. A ``LearnedProgram`` is
a composition of such experts, which a kernel runs as one more, and a ``LearnedModel`` a rule for one value; each is found from
cases, tested on fresh ones and kept as bytes. Values are bytes: a learner that measures reads numbers of eight bytes,
little-endian (``numbers`` writes them), and takes all else as labels.

    decisions = Decisions(train=60, tolerance=0.1, confidence=0.05)
    model = LearnedModel.learn("example.point", "example.side", cases, [Directions(3), Prototypes(8)], decisions)
    if model is not None:
        model(numbers(0.5, 1.5))
"""

from __future__ import annotations

import os
import struct
from array import array
from collections.abc import Iterable, Sequence
from dataclasses import astuple, dataclass
from itertools import accumulate
from typing import Any, ClassVar

from nca import native

Case = tuple[Sequence[bytes], bytes]
"""The bytes of a program's inputs and of the right answer."""
Pair = tuple[bytes, bytes]
"""The bytes of a model's input and of the right answer."""


class _Learner:
    """A learner of models by its number in Elisa. Its fields are the limits that Elisa takes in their order."""

    kind: ClassVar[int]

    def _row(self) -> tuple[list[int], float]:
        return [self.kind, *astuple(self), 0, 0, 0][:4], 0.0  # type: ignore[call-overload]


@dataclass(frozen=True)
class Table(_Learner):
    """The commonest answer to each value, and the commonest of all to one that no case has."""

    kind: ClassVar[int] = 0


@dataclass(frozen=True)
class Intervals(_Learner):
    """Intervals of one number, each with its commonest answer."""

    kind: ClassVar[int] = 1
    most: int


@dataclass(frozen=True)
class Directions(_Learner):
    """A cut along the direction between the vectors of two answers, for at most ``pairs`` pairs of answers."""

    kind: ClassVar[int] = 2
    pairs: int


@dataclass(frozen=True)
class Products(_Learner):
    """The same among the products of a vector's numbers up to ``degree``, of which there may be ``most``."""

    kind: ClassVar[int] = 3
    degree: int
    most: int
    pairs: int


@dataclass(frozen=True)
class Prototypes(_Learner):
    """The answer of the nearest prototype: at most ``most``, ``each`` for one answer, moved ``steps`` times."""

    kind: ClassVar[int] = 4
    most: int
    each: int = 1
    steps: int = 3


@dataclass(frozen=True)
class Line(_Learner):
    """The line that comes nearest to a number for each number."""

    kind: ClassVar[int] = 5


@dataclass(frozen=True)
class Map(_Learner):
    """The affine map that comes nearest to a vector for each vector."""

    kind: ClassVar[int] = 6


@dataclass(frozen=True)
class Curve(_Learner):
    """A number for each vector from at most ``most`` products of its numbers, whose degree grows up to ``degree`` until no case
    is farther than ``tolerance`` off."""

    kind: ClassVar[int] = 7
    degree: int
    most: int
    tolerance: float

    def _row(self) -> tuple[list[int], float]:
        return [self.kind, self.degree, self.most, 0], self.tolerance


@dataclass(frozen=True)
class Answer:
    value: bytes
    confidence: float
    """The least that an expert on the way held its answer right with."""
    calls: int
    cost: float


@dataclass(frozen=True)
class Installed:
    """An expert of a kernel by its number there, and that of the plan that asks it alone."""

    expert: int
    plan: int


def _allowed(calls: int | None, funds: float | None) -> dict[str, float]:
    return {"calls": -1 if calls is None else calls, "funds": -1.0 if funds is None else funds}


def _answer(row: dict[str, Any]) -> Answer:
    return Answer(bytes(row["bytes"]), row["confidence"], row["calls"], row["cost"])


def numbers(*values: float) -> bytes:
    """Numbers as the bytes that models read and give."""
    return struct.pack(f"<{len(values)}d", *values)


def read_numbers(value: bytes) -> tuple[float, ...]:
    """The numbers in such bytes."""
    return struct.unpack(f"<{len(value) // 8}d", value)


def _joined(parts: Iterable[bytes]) -> tuple[bytes, array[int]]:
    """Bytes one after another, and where each ends."""
    held = list(parts)
    return b"".join(held), array("q", accumulate(map(len, held)))


def _rows(learners: Iterable[_Learner]) -> tuple[array[int], array[float]]:
    """The numbers of learners one after another, and the tolerance of each."""
    rows = [learner._row() for learner in learners]
    return array("q", (number for row, _ in rows for number in row)), array("d", (tolerance for _, tolerance in rows))


class Decisions:
    """What decisions about learned things may err: all together admit something that is wrong more often than ``tolerance``
    with at most the chance ``confidence``, where the cases are independent draws.

    ``train`` gives the training cases, or those of each stage, which rise. ``validation_cases`` fixes a test's size and lets it
    allow errors; without it a test allows none. ``position`` is the first case of a stream that no decision has drawn.
    """

    def __init__(self, train: int | Sequence[int], tolerance: float, confidence: float, *, validation_cases: int | None = None,
                 known_decisions: int | None = None) -> None:
        self._native = native.required("learned")
        terms = dict(tolerance=tolerance, confidence=confidence, validation_cases=validation_cases or 0, batch_limit=0,
                     known_decisions=known_decisions or 0)
        stages = array("q", [train] if isinstance(train, int) else train)
        try:
            self._held = self._native.open_decisions(terms, stages)
        except self._native.CertificationError as error:
            raise ValueError("the terms are out of range, or the stages do not rise from one case on") from error
        self.position = 0
        self.refused: int | None = None
        """Why the last decision admitted nothing, by Elisa's ``RefusalReason``."""

    def __getstate__(self) -> tuple[bytes, int]:
        return self._native.saved_decisions(self._held), self.position

    def __setstate__(self, state: tuple[bytes, int]) -> None:
        self._native = native.required("learned")
        try:
            self._held = self._native.restored_decisions(state[0])
        except self._native.CertificationError as error:
            raise ValueError("the saved decisions are damaged") from error
        self.position, self.refused = state[1], None

    @property
    def decisions(self) -> int:
        """How many were made."""
        return self._native.decision_counts(self._held)[0]

    @property
    def labels(self) -> int:
        """How many cases they drew."""
        return self._native.decision_counts(self._held)[1]

    def _made(self, row: dict[str, Any]) -> bytes | None:
        self.position = row["position"]
        self.refused = None if row["image"] else row["reason"]
        return bytes(row["image"]) or None


class LearnedModel:
    """A rule for one value, ready to answer. Its pickle is the bytes that Elisa saved."""

    def __init__(self, image: bytes) -> None:
        self._native = native.required("learned")
        try:
            self._held = self._native.open_model(image)
        except self._native.LearnedRefusal as error:
            raise ValueError("these are not the bytes of a model") from error
        self.image = image

    def __reduce__(self) -> tuple[type[LearnedModel], tuple[bytes]]:
        return LearnedModel, (self.image,)

    @classmethod
    def fit(cls, given: str, output: str, cases: Iterable[Pair], learners: Sequence[_Learner], *, most: int = 4,
            within: float = 0.0, middle: bool = False) -> list[LearnedModel]:
        """What learners offer for all of these cases, at most ``most``, those right on the most cases first. Nothing vouches
        for them. A number is right that is no farther than ``within`` off; ``middle`` puts cuts between two numbers."""
        kernel = native.required("learned")
        values, ends = _joined(part for case in cases for part in case)
        images = kernel.fit_models(given.encode(), output.encode(), values, ends, *_rows(learners),
                                   {"candidates": most, "within": within, "middle": middle})
        return [cls(bytes(image)) for image in images]

    @classmethod
    def learn(cls, given: str, output: str, cases: Iterable[Pair], learners: Sequence[_Learner], decisions: Decisions, *,
              most: int = 4, within: float = 0.0, middle: bool = False) -> LearnedModel | None:
        """A model that passed a test on cases after those it was fitted to, or ``None``. The cases are drawn from
        ``decisions.position`` on."""
        kernel = native.required("learned")
        values, ends = _joined(part for case in cases for part in case)
        image = decisions._made(kernel.learn_model(
            decisions._held, given.encode(), output.encode(), values, ends, decisions.position,
            *_rows(learners), {"candidates": most, "within": within, "middle": middle}))
        return None if image is None else cls(image)

    @property
    def confidence(self) -> float:
        """How sure the model says it is: by its test, or else the share of its own cases on which it is right."""
        return self._native.model_confidence(self._held)

    def __call__(self, value: bytes) -> bytes | None:
        """What the model makes of a value, or ``None`` where it makes nothing of it."""
        return bytes(self._native.answer_model(self._held, value)) or None


class LearnedProgram:
    """A composition of a kernel's experts, which it names by their references. Its pickle is the bytes that Elisa saved."""

    def __init__(self, image: bytes) -> None:
        kernel = native.required("learned")
        try:
            row = kernel.describe_program(image)
        except kernel.LearnedRefusal as error:
            raise ValueError("these are not the bytes of a program") from error
        self.image = image
        self.inputs = tuple(bytes(name).decode() for name in row["given"])
        self.output = bytes(row["output"]).decode()
        self.experts = tuple(bytes(reference).decode() for reference in row["experts"])

    def __reduce__(self) -> tuple[type[LearnedProgram], tuple[bytes]]:
        return LearnedProgram, (self.image,)


class LibraryKernel:
    """Experts in libraries and learned programs, which Elisa plans with and runs."""

    def __init__(self, *, depth: int = 8, answer_bytes: int = 65536) -> None:
        self._native = native.required("learned")
        self._held = self._native.open_kernel(depth, answer_bytes)

    def install_library(self, path: str | os.PathLike[str]) -> int:
        """Add the expert of a library that describes itself, and give its number."""
        return self._native.install_library(self._held, os.fsencode(path) + b"\0")

    def install(self, learned: LearnedProgram, identity: str, version: str = "1") -> Installed:
        """Add a program as an expert, which costs what its experts cost. Plans use it where it is the cheapest for a type;
        ``ask`` runs it itself."""
        return Installed(**self._native.install_program(self._held, learned.image, identity.encode(), version.encode()))

    def ask(self, expert: Installed, *values: bytes, calls: int | None = None, funds: float | None = None) -> Answer:
        """The answer of an expert that was installed, and of no other."""
        joined, ends = _joined(values)
        return _answer(self._native.ask_plan(self._held, expert.plan, joined, ends, _allowed(calls, funds)))

    def answer(self, given: Sequence[tuple[str, bytes]], output: str, *, calls: int | None = None,
               funds: float | None = None) -> Answer:
        """The answer of the cheapest plan that Elisa finds from these typed values to ``output``. ``LearnedRefusal`` says why there is
        none: no plan leads there, the allowance ran out, or an expert abstained or failed."""
        types, type_ends = _joined(name.encode() for name, _ in given)
        values, ends = _joined(value for _, value in given)
        return _answer(self._native.answer_goal(self._held, types, type_ends, values, ends, output.encode(),
                                                _allowed(calls, funds)))

    def learn(self, inputs: Sequence[str], output: str, cases: Iterable[Case], decisions: Decisions, *, largest: int = 7,
              work: int = 100000, depth: int = 8, expansions: int = 10000, value_bytes: int = 65536) -> LearnedProgram | None:
        """A program over the experts in libraries that passed a test on cases after those it was searched with, or ``None``.
        ``largest`` bounds the experts and inputs in it, ``work`` a search by size, and ``depth`` and ``expansions`` one that
        follows the experts' witnesses."""
        types, type_ends = _joined(name.encode() for name in inputs)
        values, ends = _joined(part for given, answer in cases for part in (*given, answer))
        image = decisions._made(self._native.learn_program(
            self._held, decisions._held, types, type_ends, output.encode(), values, ends, decisions.position,
            array("q", (largest, work, depth, expansions, value_bytes))))
        return None if image is None else LearnedProgram(image)
