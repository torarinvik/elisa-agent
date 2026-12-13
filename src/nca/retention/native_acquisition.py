"""Acquiring native experts with a native learner, a whole decision in Elisa (§20.9, §20.22).

``NativeAcquirer`` is the native form of a ``CertifiedAcquirer`` with one training stage, a fixed-size test of
``validation_cases`` and a learner library as its fitter (``nca_fit_v1`` and ``nca_fitted_step_v1``, see
``native/abi/expert_abi.elisa``). A decision is one Elisa call (``acquire_fitted``,
``native/retention/acquiring.elisa.inc``) that keeps the order the acquirer's guarantee needs: it plans the
decision's cutoff before any case is drawn, draws the training cases from the stream, has the learner fit them,
and tests the fitted version on the fresh cases after them. Decision ``k`` is tested at its share
``confidence / ((k + 1)(k + 2))`` as ``CertifiedAcquirer`` tests it, so the same bound holds over all decisions.
An admitted version is its learner and parameters; ``NativeReplay.fitted`` installs one as a route's version.
"""
from __future__ import annotations

import math
from array import array
from pathlib import Path
from typing import NamedTuple

from nca import native
from nca.retention.certification import validate_batch_limit, validate_validation_cases
from nca.retention.sampled import required_cases
from nca.retention.testing import FreshCases

# The kernel's statuses (Testing and Acquisition): admitted, then those besides a test's verdict.
_ADMITTED, _REJECTED, _NEEDS_ROOM = 1, 0, -4
# The decisions and confidences whose plan the kernel settles exactly (`decision_plan`).
_DECISIONS, _LEAST_CONFIDENCE = 2**26, 1e-280


class Acquired(NamedTuple):
    """A decision's outcome: whether the fitted version was admitted (``None`` where the plan certifies nothing at
    the decision's level, the stream ran out or the learner could not fit), the labels drawn, the test's errors and
    expert and judge calls, and the admitted version's parameters."""

    admitted: bool | None
    labels: int
    errors: int
    calls: int
    parameters: bytes | None


class NativeAcquirer:
    """Fit a native expert with ``learner`` on ``train`` cases and certify it on ``validation_cases`` fresh ones.

    ``capacity`` bounds an answer's bytes, ``answer_confidence`` is the least chance an answer needs to stand, and
    ``judge`` judges answers (``nca_judge_v1``) in place of equal bytes. ``decisions`` and ``labels`` count as a
    ``CertifiedAcquirer``'s do.
    """

    def __init__(self, learner: Path, *, train: int, tolerance: float, confidence: float, validation_cases: int,
                 capacity: int, judge: Path | None = None, answer_confidence: float = 0.0,
                 batch_limit: int | None = None) -> None:
        if type(train) is not int or train < 1:
            raise ValueError("training needs at least one case")
        if type(capacity) is not int or capacity < 1 or not 0.0 <= answer_confidence <= 1.0:
            raise ValueError("expected a positive capacity and an answer confidence in [0, 1]")
        validate_batch_limit(batch_limit)
        validate_validation_cases(validation_cases)
        required_cases(tolerance, confidence)
        if not (type(confidence) is float and _LEAST_CONFIDENCE <= confidence and type(tolerance) is float
                and math.isfinite(tolerance)):
            raise ValueError("a native plan needs float confidence and tolerance it settles exactly")
        module = native.load("episodes")
        if module is None or not hasattr(module, "acquire_fitted"):
            raise RuntimeError("native acquisition requires a compiled episodes extension with acquire_fitted")
        self._acquire = module.acquire_fitted
        self._examining = dict(expert=native.library_path(learner),
                               judge=b"" if judge is None else native.library_path(judge),
                               capacity=capacity, confidence=answer_confidence)
        self._plan = dict(confidence=confidence, decisions=1, stages=1, cases=validation_cases, tolerance=tolerance)
        self._drawing = dict(train=train, batch_limit=batch_limit or 0, first=0)
        self._parameters = bytearray()
        self._counters, self._level = array("q", bytes(8 * 7)), array("d", [0.0])
        self.decisions = 0
        self.labels = 0

    @property
    def level(self) -> float:
        """The level the last decision was tested at."""
        return self._level[0]

    def __call__(self, stream: FreshCases) -> Acquired:
        """Decide one acquisition on the stream's undrawn cases, and move its place past those drawn."""
        index = self.decisions
        if index >= _DECISIONS:
            raise RuntimeError("the native plan settles at most 2**26 decisions")
        self._plan["decisions"] = (index + 1) * (index + 2)
        self._drawing["first"] = stream.position
        counters = self._counters
        while True:
            self._acquire(self._examining, self._plan, self._drawing, stream.labelled._record, self._parameters,
                          counters, self._level)
            if counters[0] != _NEEDS_ROOM:
                break
            self._parameters.extend(bytes(counters[5] - len(self._parameters)))
        self.decisions += 1
        status, drawn = counters[0], counters[1]
        stream.position += drawn
        self.labels += drawn
        admitted = True if status == _ADMITTED else False if status == _REJECTED else None
        return Acquired(admitted, drawn, counters[3], counters[4],
                        bytes(self._parameters[:counters[5]]) if admitted else None)
