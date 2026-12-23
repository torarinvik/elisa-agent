"""Acquiring native experts with a native learner, whole decisions in Elisa (§20.9, §20.22).

``NativeAcquirer`` is a handle of ``LibraryAcquirer`` (``native/public/learned/library_acquiring.elisa``), the form of a
``CertifiedAcquirer`` for a learner library (``nca_fit_v1`` and ``nca_fitted_step_v1``, see
``native/abi/expert_abi.elisa``) with one training stage and a fixed-size test of ``validation_cases``. An admitted
version is its learner and parameters; ``NativeReplay.fitted`` installs one as a route's version.

A ``CaseSource`` is a stream made by a native source library (``nca_cases_v1``,
``native/retention/sourcing.elisa.inc``) instead of cases packed in Python.
"""
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path
from types import ModuleType
from typing import Any, NamedTuple

from nca import native
from nca.retention.certification import validate_batch_limit, validate_validation_cases
from nca.retention.sampled import required_cases
from nca.retention.testing import FreshCases


# The kernel's verdicts (LibraryVerdict) that decide; the others leave a decision open.
_VERDICTS = {0: True, 1: False}


class Acquired(NamedTuple):
    """A decision's outcome: whether the fitted version was admitted (``None`` where the plan certifies nothing at
    the decision's level, the stream ran out or the learner could not fit), the labels drawn, the test's errors and
    expert and judge calls, and the admitted version's parameters."""

    admitted: bool | None
    labels: int
    errors: int
    calls: int
    parameters: bytes | None


class CaseSource:
    """The cases a native source library makes from ``settings``, with the place of the next undrawn one."""

    def __init__(self, library: Path, settings: bytes = b"", position: int = 0) -> None:
        if type(position) is not int or position < 0:
            raise ValueError("a stream's place is a nonnegative index")
        self.path, self.settings, self.position = library, bytes(settings), position


class AcquisitionBatch:
    """Outcomes in the order of the decisions, with the level of each. The kernel holds them."""

    def __init__(self, kernel: ModuleType, kept: Any) -> None:
        self._kernel, self._kept = kernel, kept
        self._counts: list[int] = kernel.decision_counts(kept)
        self.levels: list[float] = kernel.decision_levels(kept)

    def __len__(self) -> int:
        return len(self.levels)

    def acquired(self, stream: int) -> Acquired:
        if not 0 <= stream < len(self.levels):
            raise IndexError("no decision at this index")
        verdict, labels, errors, calls = self._counts[4 * stream:4 * stream + 4]
        return Acquired(_VERDICTS.get(verdict), labels, errors, calls,
                        self._kernel.decision_parameters(self._kept, stream) if verdict == 0 else None)


class NativeAcquirer:
    """Fit a native expert with ``learner`` on ``train`` cases and certify it on ``validation_cases`` fresh ones.

    ``capacity`` bounds an answer's bytes, ``answer_confidence`` is the least chance an answer needs to stand, and
    ``judge`` judges answers (``nca_judge_v1``) in place of equal bytes. ``decisions`` and ``labels`` count as a
    ``CertifiedAcquirer``'s do.
    """

    def __init__(self, learner: Path, *, train: int, tolerance: float, confidence: float, validation_cases: int,
                 capacity: int, judge: Path | None = None, answer_confidence: float = 0.0,
                 batch_limit: int | None = None) -> None:
        validate_batch_limit(batch_limit)
        validate_validation_cases(validation_cases)
        required_cases(tolerance, confidence)
        self._kernel = native.required("episodes")
        self._kept = self._refusing(
            self._kernel.open_acquirer, _path(learner), b"" if judge is None else _path(judge),
            dict(train=train, validation_cases=validation_cases, tolerance=tolerance, confidence=confidence,
                 capacity=capacity, answer_confidence=answer_confidence, batch_limit=batch_limit or 0))

    def _refusing(self, function: Any, *arguments: Any) -> Any:
        try:
            return function(*arguments)
        except self._kernel.LibraryAcquiringError as error:
            if error.variant == "Setting":
                raise ValueError("expected at least one training case, a positive capacity, and a confidence and a tolerance "
                                 "between nought and one") from error
            raise

    @property
    def decisions(self) -> int:
        return int(self._kernel.acquirer_spent(self._kept)[0])

    @property
    def level(self) -> float:
        """The level that the last decision was tested at."""
        return float(self._kernel.acquirer_level(self._kept))

    @property
    def labels(self) -> int:
        """The labels that all decisions drew."""
        return int(self._kernel.acquirer_spent(self._kept)[1])

    def __call__(self, stream: FreshCases | CaseSource) -> Acquired:
        """Decide one acquisition on the stream's undrawn cases, and move its place past those drawn."""
        return self.decide_many(stream, 1).acquired(0)

    def decide_many(self, stream: FreshCases | CaseSource, count: int) -> AcquisitionBatch:
        """Take consecutive decisions on one stream with one confidence schedule.

        Each starts after the cases that the one before it drew. Where an exception ends them, the decisions before it
        stay counted and their cases drawn.
        """
        if type(count) is not int or count < 0:
            raise ValueError("the number of decisions must be a nonnegative integer")
        before = self.labels
        try:
            if isinstance(stream, CaseSource):
                made = self._kernel.acquire_from_library(self._kept, _path(stream.path), stream.settings, stream.position, count)
            else:
                made = self._kernel.acquire_packed(self._kept, stream.labelled._record, stream.position, count)
        finally:
            stream.position += self.labels - before
        return AcquisitionBatch(self._kernel, made)

    def first_decisions(self, source: Path, settings: Sequence[bytes]) -> AcquisitionBatch:
        """Each stream's first decision, as a fresh acquirer with this one's settings would take it, for every
        stream of ``source`` that ``settings`` names. This acquirer's own count is unchanged."""
        return AcquisitionBatch(self._kernel, self._kernel.acquire_first(self._kept, _path(source), settings))


def _path(library: Path) -> bytes:
    return native.library_path(library)[:-1]
