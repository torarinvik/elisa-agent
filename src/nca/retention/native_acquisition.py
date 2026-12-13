"""Acquiring native experts with a native learner, a whole decision in Elisa (§20.9, §20.22).

``NativeAcquirer`` is the native form of a ``CertifiedAcquirer`` with one training stage, a fixed-size test of
``validation_cases`` and a learner library as its fitter (``nca_fit_v1`` and ``nca_fitted_step_v1``, see
``native/abi/expert_abi.elisa``). A decision is one Elisa call (``acquire_fitted``,
``native/retention/acquiring.elisa.inc``) that keeps the order the acquirer's guarantee needs: it plans the
decision's cutoff before any case is drawn, draws the training cases from the stream, has the learner fit them,
and tests the fitted version on the fresh cases after them. Decision ``k`` is tested at its share
``confidence / ((k + 1)(k + 2))`` as ``CertifiedAcquirer`` tests it, so the same bound holds over all decisions.
An admitted version is its learner and parameters; ``NativeReplay.fitted`` installs one as a route's version.

A ``CaseSource`` is a stream made by a native source library (``nca_cases_v1``,
``native/retention/sourcing.elisa.inc``) instead of cases packed in Python: the decision's call makes the cases
it may draw (``acquire_sourced``), so no case passes through Python.
"""
from __future__ import annotations

import math
from array import array
from pathlib import Path
from collections.abc import Sequence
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


class CaseSource:
    """The cases a native source library makes from ``settings``, with the place of the next undrawn one."""

    def __init__(self, library: Path, settings: bytes = b"", position: int = 0) -> None:
        if type(position) is not int or position < 0:
            raise ValueError("a stream's place is a nonnegative index")
        self.path, self.settings, self.position = native.library_path(library), bytes(settings), position


class SourcedDecisions:
    """The first decisions of many streams of one source, as the arrays one Elisa call filled: ``acquired(k)`` is
    stream ``k``'s outcome. A stream whose learner needed more than ``room`` bytes reports it as not admitted."""

    def __init__(self, counters: array[int], levels: array[float], parameters: bytearray, room: int) -> None:
        self.counters, self.levels, self.parameters, self.room = counters, levels, parameters, room

    def __len__(self) -> int:
        return len(self.levels)

    def acquired(self, stream: int) -> Acquired:
        status, drawn, _, errors, calls, fit, _ = self.counters[7 * stream:7 * stream + 7]
        admitted = True if status == _ADMITTED else False if status == _REJECTED else None
        first = self.room * stream
        return Acquired(admitted, drawn, errors, calls, bytes(self.parameters[first:first + fit]) if admitted else None)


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
        if module is None or not hasattr(module, "acquire_fitted") or not hasattr(module, "acquire_sourced"):
            raise RuntimeError("native acquisition requires a compiled episodes extension with acquire_sourced")
        self._acquire, self._acquire_sourced = module.acquire_fitted, module.acquire_sourced
        self._acquire_many = getattr(module, "acquire_sourced_many", None)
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

    def __call__(self, stream: FreshCases | CaseSource) -> Acquired:
        """Decide one acquisition on the stream's undrawn cases, and move its place past those drawn."""
        index = self.decisions
        if index >= _DECISIONS:
            raise RuntimeError("the native plan settles at most 2**26 decisions")
        self._plan["decisions"] = (index + 1) * (index + 2)
        self._drawing["first"] = stream.position
        counters = self._counters
        while True:
            if isinstance(stream, CaseSource):
                self._acquire_sourced(self._examining, self._plan, self._drawing, stream.path, stream.settings,
                                      self._parameters, counters, self._level)
            else:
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

    def first_decisions(self, source: Path, settings: Sequence[bytes], *, room: int) -> SourcedDecisions:
        """Each stream's first decision, as a fresh acquirer with this one's settings would take it, for every
        stream of ``source`` that ``settings`` names, in one Elisa call. This acquirer's own count is unchanged.
        ``room`` is the bytes each stream's parameters may take."""
        if self._acquire_many is None:
            raise RuntimeError("batched acquisition requires a compiled episodes extension with acquire_sourced_many")
        if type(room) is not int or room < 0:
            raise ValueError("the parameters' room is a nonnegative number of bytes")
        count = len(settings)
        ends = array("q", bytes(8 * count))
        total = 0
        for stream, piece in enumerate(settings):
            total += len(piece)
            ends[stream] = total
        decisions = SourcedDecisions(array("q", bytes(56 * count)), array("d", bytes(8 * count)),
                                     bytearray(room * count), room)
        # A first decision is tested at its share of the confidence, as `__call__` tests decision 0.
        plan = dict(self._plan, decisions=2)
        self._acquire_many(self._examining, plan, dict(self._drawing, first=0), native.library_path(source),
                           b"".join(settings), ends, room, decisions.parameters, decisions.counters, decisions.levels)
        return decisions
