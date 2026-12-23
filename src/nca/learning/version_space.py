"""Finite realizable learning with refusal on hypothesis disagreement."""

from array import array
from collections.abc import Callable, Iterable, Sequence
from itertools import accumulate
from pathlib import Path
from typing import Any, Generic, TypeVar

from nca import native
from nca.learning.behaviour_table import Narrowing
from nca.retention.testing import LabelledCases
from nca.runtime import UnresolvedRequest

_NO_QUESTION, _REFUSED = -1, -2

X = TypeVar("X")
Y = TypeVar("Y")


class Families:
    """The parts of a caller's hypotheses, family by family, which the kernel asks one after another.

    Family ``f`` ends at ``ends[f]`` in ``parts``. Each call adds the answers it asked for to ``spent``.
    """

    def __init__(self, parts: tuple[Callable[[Any], Any], ...], ends: array[int], kernel: Any = None) -> None:
        self.parts, self.ends = parts, ends
        self._kernel = kernel or native.required("searches")

    def _caller(self, cases: Iterable[Any], joint: bool = False) -> tuple[Any, ...]:
        """In the order in which the kernel reads it (``AgreeingHeld``)."""
        return self.parts, tuple(cases), joint, UnresolvedRequest, [], []

    @property
    def products(self) -> int:
        """How many choices of one part from each family there are."""
        return int.from_bytes(self._kernel.hypothesis_products(self.ends), "little")

    def product(self, number: int) -> tuple[Callable[[Any], Any], ...]:
        """The parts of one such choice. The next number takes the next part of the last family."""
        digits = number.to_bytes((number.bit_length() + 7) // 8, "little")
        return tuple(map(self.parts.__getitem__, self._kernel.hypothesis_product(self.ends, digits)))

    def fitted(self, observations: Sequence[tuple[Any, Any]], *, joint: bool) -> tuple["Families", int]:
        """The parts that answer as was observed, with how many answers were asked for."""
        ends, spent = array("q", self.ends), array("q", [0])
        try:
            kept = self._kernel.fit_hypotheses(self.ends, len(observations), ends, spent,
                                               self._caller(map(tuple, observations), joint))
        except self._kernel.AgreementError as error:
            if error.variant != "Refuted":
                raise
            raise ValueError("no hypothesis is consistent with the observations") from None
        return Families(tuple(map(self.parts.__getitem__, kept)), ends, self._kernel), spent[0]

    def united(self, inputs: Any, spent: array[int]) -> list[Any]:
        """The answer of each family on an input, on which its parts must agree."""
        caller = self._caller((inputs,))
        try:
            self._kernel.ask_hypotheses(self.ends, spent, caller)
        except self._kernel.AgreementError as error:
            if error.variant != "Divided":
                raise
            raise UnresolvedRequest("consistent hypotheses disagree") from None
        return caller[-1]

    def question(self, inputs: Sequence[Any], spent: array[int]) -> int | None:
        """The first input that leaves the fewest products of parts whatever is observed there, if fewer than all."""
        found = self._kernel.choose_question(self.ends, len(inputs), spent, self._caller(inputs))
        return found if found >= 0 else None


class VersionSpace(Generic[X, Y]):
    """Keep every supplied predictor consistent with observed final answers.

    Sound generalization requires correct observations and a true predictor in
    the complete supplied family. Predictors must remain unchanged and equality
    must faithfully compare outputs. This is not a statistical certificate.
    Callbacks own their execution bounds; a budget exception aborts fitting,
    rather than silently removing a possibly true hypothesis.
    """

    def __init__(self, hypotheses: Sequence[Callable[[X], Y]], observations: Sequence[tuple[X, Y]],
                 *, max_candidates: int) -> None:
        if type(max_candidates) is not int or max_candidates < 1:
            raise ValueError("candidate limit must be positive")
        if not hypotheses or len(hypotheses) > max_candidates or not observations:
            raise ValueError("a complete bounded family and nonempty observations are required")
        fitted, self.fit_evaluations = Families(tuple(hypotheses), array("q", [len(hypotheses)])).fitted(observations, joint=False)
        self._families = fitted
        self.prediction_evaluations = 0

    @property
    def hypotheses(self) -> tuple[Callable[[X], Y], ...]:
        """The retained predictors, in the order given."""
        return self._families.parts

    @property
    def hypothesis_count(self) -> int:
        """Number of retained joint predictors, including duplicates."""
        return len(self.hypotheses)

    def predict(self, inputs: X) -> Y:
        """What every retained predictor answers; ``UnresolvedRequest`` where they differ."""
        spent = array("q", [0])
        try:
            return self._families.united(inputs, spent)[0]
        finally:
            self.prediction_evaluations += spent[0]

    def refine(self, observations: Sequence[tuple[X, Y]]) -> "VersionSpace[X, Y]":
        """Return a new version filtered by additional observations.

        The existing version remains unchanged if fitting fails.
        """
        return VersionSpace(self.hypotheses, observations, max_candidates=len(self.hypotheses))

    def choose_disagreement(self, inputs: Sequence[X], *, max_inputs: int) -> int | None:
        """Return the index of the input with the smallest worst-case survivor set.

        No observations are requested. Ties retain input order; predictors
        must all produce an answer or the underlying refusal propagates.
        """
        if type(max_inputs) is not int or max_inputs < 1 or len(inputs) > max_inputs:
            raise ValueError("input enumeration exceeds its positive bound")
        spent = array("q", [0])
        try:
            return self._families.question(inputs, spent)
        finally:
            self.prediction_evaluations += spent[0]


class NativeVersionSpace:
    """A version space whose hypotheses are native experts, fitted and asked in Elisa.

    A hypothesis is a library exporting ``nca_step_v1``; it is kept while it answers every observed case with
    exactly its label, and an abstention agrees with nothing. ``capacity`` bounds an answer's bytes and
    ``confidence`` is the least chance an answer needs to stand. The assumptions of ``VersionSpace`` apply:
    correct observations, a true hypothesis in the family, and hypotheses that answer a case alike whenever asked.
    Without observations every hypothesis is kept, as a behaviour table starts.
    """

    def __init__(self, hypotheses: Sequence[Path], observations: LabelledCases | None, *, capacity: int,
                 confidence: float = 0.0, max_candidates: int) -> None:
        if type(max_candidates) is not int or max_candidates < 1:
            raise ValueError("candidate limit must be positive")
        if not hypotheses or len(hypotheses) > max_candidates or (observations is not None and not len(observations)):
            raise ValueError("a complete bounded family and nonempty observations are required")
        if type(capacity) is not int or capacity < 1 or not 0.0 <= confidence <= 1.0:
            raise ValueError("expected a positive capacity and a confidence in [0, 1]")
        paths = [native.library_path(path) for path in hypotheses]
        self.capacity = capacity
        self._family = dict(paths=b"".join(paths), ends=array("q", accumulate(map(len, paths))),
                            capacity=capacity, confidence=confidence)
        self._kept = bytearray(b"\x01" * len(paths))
        self.fit_evaluations = self.prediction_evaluations = 0
        self._counters = array("q", [0, 0])
        if observations is not None:
            self._fit(observations)

    def _module(self) -> object:
        module = native.load("episodes")
        if module is None or not hasattr(module, "version_fit"):
            raise RuntimeError("native version spaces require a compiled episodes extension with version_fit")
        return module

    def _fit(self, observations: LabelledCases) -> None:
        kept = bytearray(self._kept)
        retained = self._module().version_fit(self._family, observations._record, kept, self._counters)  # type: ignore[attr-defined]
        self.fit_evaluations += self._counters[0]
        if not retained:
            raise ValueError("no hypothesis is consistent with the observations")
        self._kept = kept

    @property
    def hypothesis_count(self) -> int:
        return sum(self._kept)

    @property
    def kept(self) -> tuple[int, ...]:
        """The places, in the family given, of the hypotheses still kept."""
        return tuple(index for index, mark in enumerate(self._kept) if mark)

    def refine(self, observations: LabelledCases) -> None:
        """Drop the kept hypotheses that disagree with further observations; unchanged if none would stay."""
        if not len(observations):
            raise ValueError("nonempty observations are required")
        self._fit(observations)

    def predict_into(self, inputs: bytes | bytearray, ends: array[int], outputs: bytearray, lengths: array[int]) -> int:
        """Answer packed cases in one crossing and return how many were answered.

        Case ``index`` ends at ``ends[index]`` in ``inputs``; its answer is written at ``capacity * index`` in
        ``outputs`` with its length in ``lengths``, nought where the kept hypotheses do not all give one answer.
        """
        answered = self._module().version_predict(self._family, self._kept, inputs, ends, outputs, lengths,  # type: ignore[attr-defined]
                                                  self._counters)
        self.prediction_evaluations += self._counters[0]
        return int(answered)

    def predict(self, inputs: bytes) -> bytes:
        """The answer every kept hypothesis gives; ``UnresolvedRequest`` where they do not all give one."""
        output, length = bytearray(self.capacity), array("q", [0])
        if not self.predict_into(inputs, array("q", [len(inputs)]), output, length):
            raise UnresolvedRequest("consistent hypotheses disagree")
        return bytes(output[:length[0]])

    def choose_disagreement(self, inputs: Sequence[bytes], *, max_inputs: int) -> int | None:
        """The first input whose commonest answer the fewest kept hypotheses give, if fewer than all of them."""
        if type(max_inputs) is not int or max_inputs < 1 or len(inputs) > max_inputs:
            raise ValueError("input enumeration exceeds its positive bound")
        if not inputs:
            return None
        chosen = self._module().version_question(self._family, self._kept, b"".join(inputs),  # type: ignore[attr-defined]
                                                 array("q", accumulate(map(len, inputs))), self._counters)
        self.prediction_evaluations += self._counters[0]
        if chosen == _REFUSED:
            raise UnresolvedRequest("a kept hypothesis gives no answer to a candidate question")
        return None if chosen == _NO_QUESTION else int(chosen)

    def keep_classes(self, pool: Sequence[bytes]) -> tuple[int, ...]:
        """Keep one hypothesis of each behaviour class on ``pool``, the earliest, in one Elisa call (§50.10).

        Hypotheses answering every pool case alike, abstentions included, form one class. Returns, for each
        hypothesis of the family, the place of its class's earliest member, and -1 for one no longer kept.
        """
        if not pool:
            raise ValueError("behaviour classes need a nonempty pool")
        classes = array("q", bytes(8 * len(self._kept)))
        self.classes_into(b"".join(pool), array("q", accumulate(map(len, pool))), classes)
        return tuple(classes)

    def classes_into(self, inputs: bytes | bytearray, ends: array[int], classes: array[int]) -> int:
        """``keep_classes`` on a packed pool, case ``index`` ending at ``ends[index]``, writing each
        hypothesis's class into ``classes``; returns the classes found."""
        found = self._module().behaviour_classes(self._family, self._kept, inputs, ends,  # type: ignore[attr-defined]
                                                 classes, self._counters)
        self.prediction_evaluations += self._counters[0]
        self._kept = bytearray(int(member == index) for index, member in enumerate(classes))
        return int(found)

    def narrow(self, cases: LabelledCases) -> Narrowing[int]:
        """Read a goal's labelled cases in turn until at most one kept hypothesis agrees, in one Elisa call.

        The space itself is unchanged: narrowing only proposes the earliest hypothesis left, by its place in
        the family, which must still pass fresh cases before admission (Theorem 50.10).
        """
        staying = bytearray(self._kept)
        first = self._module().version_narrow(self._family, cases._record, staying, self._counters)  # type: ignore[attr-defined]
        return Narrowing(None if first < 0 else int(first), int(self._counters[1]), int(self._counters[0]))
