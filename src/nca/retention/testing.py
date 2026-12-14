"""Fresh loss tests and scoring of one frozen native expert, decided in Elisa (§20.22).

``Examiner`` is the native form of ``certification.loss_test`` and of scoring a
frozen expert on labelled cases. A whole test or a whole scoring is one call:
Elisa asks the expert, judges each answer by the judge's ``nca_judge_v1`` or,
without one, by equal bytes, and stops a test where the Python reference would.
The caller supplies fresh cases already packed, in the order they are drawn;
a test reads them from the first and reports how many it drew. Cases it did
not draw stay fresh. An answer less sure than ``confidence`` is an error.
"""
from __future__ import annotations

from array import array
from collections.abc import Callable, Iterable
from itertools import accumulate
from pathlib import Path
from typing import Any, NamedTuple, Protocol

from nca import native
from nca.abi import Contract, Module

_ADMITTED, _INCONCLUSIVE = 1, -1


class LabelledCases:
    """Inputs and labels packed once, for any number of tests and scorings. None may be empty."""

    def __init__(self, cases: Iterable[tuple[bytes, bytes]]) -> None:
        pairs = list(cases)
        if any(not input or not label for input, label in pairs):
            raise ValueError("a case needs an input and a label")
        self._pairs = pairs
        self._count = len(pairs)
        self._record = dict(inputs=b"".join(input for input, _ in pairs),
                            input_ends=array("q", accumulate(len(input) for input, _ in pairs)),
                            labels=b"".join(label for _, label in pairs),
                            label_ends=array("q", accumulate(len(label) for _, label in pairs)))

    def __len__(self) -> int:
        return self._count


class FreshCases:
    """A stream of fresh labelled cases in draw order, packed once, with the place of the next undrawn one.

    Training draws and native tests advance the same place, so no case is read twice. ``decode`` turns a packed
    case into the pair a fitter is given.
    """

    def __init__(self, cases: Iterable[tuple[bytes, bytes]],
                 decode: Callable[[bytes, bytes], tuple[Any, Any]] | None = None) -> None:
        self.labelled = LabelledCases(cases)
        self._decode = decode
        self.position = 0

    def __len__(self) -> int:
        """The cases not yet drawn."""
        return len(self.labelled) - self.position

    def pairs(self, start: int, stop: int) -> list[tuple[Any, Any]]:
        """Cases by their place in the stream, as a fitter reads them."""
        held = self.labelled._pairs[start:stop]
        return held if self._decode is None else [self._decode(input, label) for input, label in held]

    def take(self, count: int) -> list[tuple[Any, Any]]:
        """Draw up to ``count`` cases."""
        start = self.position
        self.position = min(start + count, len(self.labelled))
        return self.pairs(start, self.position)


class Tested(NamedTuple):
    """A loss test's outcome. Its buffers belong to nobody: every field is a number."""

    passed: bool | None
    """True on admission, False beyond the error cutoff, None when the fresh cases ran out."""
    drawn: int
    """The cases charged, whole batches and a last short one alike."""
    whole: int
    """The drawn cases in whole batches: the first of them are what a later fit may retain."""
    errors: int
    calls: int
    """The expert and judge calls made."""


class Scored(NamedTuple):
    """A scoring's counts, and each case's outcome: 0 wrong, 1 right, 2 abstained."""

    right: int
    wrong: int
    abstained: int
    calls: int
    outcomes: bytearray


class Examiner:
    """One frozen native expert, asked and judged in Elisa.

    A test's verdict controls error only as its caller's plan does: fix
    ``cases`` and ``max_errors`` before any case is drawn
    (``certification.validation_plan``), and never show the expert's fitter a
    case before the test that reads it is over.
    """

    def __init__(self, expert: Path, *, capacity: int, confidence: float = 0.0, judge: Path | None = None) -> None:
        if type(capacity) is not int or capacity < 1 or not 0.0 <= confidence <= 1.0:
            raise ValueError("expected a positive capacity and a confidence in [0, 1]")
        module = native.load("episodes")
        if module is None or not hasattr(module, "loss_test"):
            raise RuntimeError("native loss tests require a compiled episodes extension with loss_test")
        self._loss_test, self._loss_tests, self._score = module.loss_test, module.loss_tests, module.score
        self._score_windows = module.score_windows
        self._examining = dict(expert=native.library_path(expert),
                               judge=b"" if judge is None else native.library_path(judge),
                               capacity=capacity, confidence=confidence)
        self._tested, self._scored = array("q", bytes(40)), array("q", bytes(32))
        self._test: tuple[tuple[int, int, int | None, int], dict[str, int]] | None = None

    def draw(self, stream: FreshCases, *, cases: int, max_errors: int = 0,
             batch_limit: int | None = None) -> Tested:
        """Test on the stream's undrawn cases and move its place past those the test drew."""
        tested = self.test(stream.labelled, cases=cases, max_errors=max_errors, batch_limit=batch_limit,
                           first=stream.position)
        stream.position += tested.drawn
        return tested

    def test(self, fresh: LabelledCases, *, cases: int, max_errors: int = 0,
             batch_limit: int | None = None, first: int = 0) -> Tested:
        """Test on fresh cases from ``first`` on, in doubling batches, rejecting as soon as errors exceed the
        cutoff."""
        terms = (cases, max_errors, batch_limit, first)
        if self._test is None or self._test[0] != terms:
            if type(cases) is not int or cases < 1 or type(max_errors) is not int or not 0 <= max_errors < cases:
                raise ValueError("test cases must be positive and the error cutoff below them")
            if batch_limit is not None and (type(batch_limit) is not int or batch_limit < 1):
                raise ValueError("certification batch limit must be a positive integer or None")
            if type(first) is not int or not 0 <= first <= len(fresh):
                raise ValueError("the first fresh case lies within the cases")
            self._test = terms, dict(cases=cases, max_errors=max_errors, batch_limit=batch_limit or 0, first=first)
        counters = self._tested
        self._loss_test(self._examining, self._test[1], fresh._record, counters)
        verdict, drawn, whole, errors, calls = counters
        return Tested(None if verdict == _INCONCLUSIVE else verdict == _ADMITTED, drawn, whole, errors, calls)

    def test_many(self, fresh: LabelledCases, firsts: array[int], *, cases: int, max_errors: int = 0,
                  batch_limit: int | None = None, counters: array[int] | None = None) -> array[int]:
        """Run one loss test from each first case in ``firsts`` in a single native call.

        Each test is the one ``test`` would run from that first case. Returns five counters a
        test in turn (verdict, drawn, whole, errors and calls, the verdict as the native code
        reports it), reusing ``counters`` if given.
        """
        if type(cases) is not int or cases < 1 or type(max_errors) is not int or not 0 <= max_errors < cases:
            raise ValueError("test cases must be positive and the error cutoff below them")
        if batch_limit is not None and (type(batch_limit) is not int or batch_limit < 1):
            raise ValueError("certification batch limit must be a positive integer or None")
        if counters is None:
            counters = array("q", [0]) * (5 * len(firsts))
        self._loss_tests(self._examining, dict(cases=cases, max_errors=max_errors, batch_limit=batch_limit or 0,
                                                first=0), fresh._record, firsts, counters)
        return counters

    @staticmethod
    def verdict(code: int) -> bool | None:
        """A native verdict code as ``Tested.passed`` gives it."""
        return None if code == _INCONCLUSIVE else code == _ADMITTED

    def score_windows(self, labelled: LabelledCases, firsts: array[int], *, cases: int, outcomes: bytearray,
                      counters: array[int] | None = None) -> array[int]:
        """``score`` each window of ``cases`` cases from each first case in ``firsts`` in a single native call.

        Each case's outcome is written at its place in ``outcomes``, one byte a labelled case. Returns four counters a
        window in turn (right, wrong, abstained and calls), reusing ``counters`` if given.
        """
        if type(cases) is not int or cases < 1 or len(outcomes) != len(labelled):
            raise ValueError("windows hold at least one case and outcomes one byte a labelled case")
        if counters is None:
            counters = array("q", [0]) * (4 * len(firsts))
        self._score_windows(self._examining, labelled._record, firsts, cases, outcomes, counters)
        return counters

    def score(self, labelled: LabelledCases, outcomes: bytearray | None = None) -> Scored:
        """Ask every case and count the right, wrong and abstained answers, reusing ``outcomes`` if given."""
        if outcomes is None:
            outcomes = bytearray(len(labelled))
        counters = self._scored
        self._score(self._examining, labelled._record, outcomes, counters)
        right, wrong, abstained, calls = counters
        return Scored(right, wrong, abstained, calls, outcomes)


class NativeTests(Protocol):
    """Where an acquirer finds the native form of a candidate's fresh test.

    Either method may return ``None``; the acquirer then tests that candidate through its Python sampler and
    predicate. A stream given for a contract is the same object each time, and the acquirer's sampler must draw
    from it too, so that training and tests never read one case twice.
    """

    def examiner(self, module: Module, contract: Contract) -> Examiner | None:
        """The frozen candidate as a native expert with its judge."""
        ...

    def stream(self, contract: Contract) -> FreshCases | None:
        """The contract's fresh cases."""
        ...
