"""Certified acquisition of learned connectors (THEORY §20.9).

An acquirer for ``planner.gaps.repair`` built from any fitter and a source of
paired cases. For each requested contract it fits on training cases, then
by default draws fresh cases and admits only if it agrees on all of them. The
``k``-th new request is tested at level ``decision_level(confidence, k)`` with
``required_cases`` fresh cases, so across all requests the probability of
admitting any connector whose error rate exceeds ``tolerance`` is at most
``confidence`` (``NCA.zeroLoss_miss``, ``NCA.acquisition_sound``), assuming
the fresh cases are independent draws from the distribution of use. Fresh
cases are drawn in doubling batches and the test stops at the first
disagreement: it admits exactly when the full test would and never draws more
(``NCA.earlyTest_admits``, ``NCA.earlyTest_reads``), so a rejection costs at
most about twice the cases read up to the first error. Each
admitted connector carries ``tolerance`` as its certified rate, for
``evidence.route_risk``. What generalizes is the fitter's concern; the test
only measures it.

With ``validation_cases``, a fixed-size binomial test permits a conservatively
chosen number of errors (§20.22). Its cutoff is fixed before fitting or draws.
The same confidence allocation applies under the fresh IID count law and
conservative numerical CDF assumptions; insufficient sizes are inconclusive.

Optional history replaces the local index by a durable reservation position,
possibly skipping levels, and reuses screened refusals in the same semantic
context. The confidence bound is unchanged when those positions are never
reused. Final admission cases remain fresh, separate from the training prefix.

Optional increasing ``stages`` stop training at the first certified candidate.
Each stage receives an equal share of the request's admission level
(``NCA.staged_acquisition_sound``); failed-test observations may train later
candidates, whose tests must still be fresh. This makes no assumption about
how fast a fitter learns and need not reduce either labels or compute.

A fitter may instead return ``Ranked`` candidates. Training alone fixes their
number and order; each stage's share is split equally among them, and they are
tested in order until one passes (§45.6, ``NCA.ranked_acquisition_sound``). A sole
candidate keeps the whole share.
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass
from typing import Any

from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.retention.sampled import decision_level, required_cases
from nca.retention.screening import FeasibilityScreen
from nca.retention.history import AcquisitionHistory
from nca.retention.certification import (loss_test, validate_batch_limit,
                                        validate_validation_cases, validation_plan)
from nca.retention.testing import NativeTests
from nca.stats import DecisionPlans, family_audit_alpha


@dataclass(frozen=True)
class Ranked:
    """Candidate builders, best first, fixed from training cases before any fresh case.

    Each builder returns one frozen expert, or ``None`` if it cannot, and runs
    only when its turn comes. Its order is a proposal, not evidence of correctness.
    """

    builders: tuple[Callable[[], Module | None], ...]


Fitter = Callable[[Contract, Sequence[Hashable], Sequence[Hashable]], Module | Ranked | None]
"""Fits an expert from input keys and labels, ranks candidates, or returns
``None`` if it cannot."""
Sampler = Callable[[Contract, int], Sequence[tuple[Any, Any]] | None]
"""Up to the given number of fresh (input, output) cases for a contract, or
``None`` if none exist; for several inputs, the input is their tuple."""


def _equal(output: Any, label: Any) -> bool:
    return bool(output == label)


def _invoke(module: Module, contract: Contract, key: Any) -> Any:
    return invoke_scoped(module, key) if len(contract.inputs) == 1 else invoke_scoped(module, *key)


class CertifiedAcquirer:
    """Certify frozen candidates, optionally screening before full fitting.

    A screen has a separate false-discard budget and requires separation sound
    for this instance's ``agree`` predicate. Its passing prefix is training
    data, never held-out evidence. See ``FeasibilityScreen`` for assumptions.
    With ``history``, only screened impossibility refusals are reused, and
    durable reservations supply both admission and screening decision indices.
    The host must declare and grant the backend's read/write effects.
    ``decisions`` counts new attempts; ``cache_hits`` counts reused refusals.
    ``train`` caps the cases supplied to each fit, not all labels consumed.
    ``stages`` is copied before sampling and must strictly increase to that cap.
    A fitted candidate must remain frozen while its fresh test runs.
    ``batch_limit`` optionally bounds certification draws, trading fewer
    unused labels on rejection for more sampling calls; training is unaffected.
    Optional ``validation_cases`` fixes a held-out size and admits a certified
    positive error count (§20.22). The cutoff is chosen before fitting or draws;
    insufficient sizes are inconclusive. None retains zero-error admission.
    ``known_decisions`` fixes how many requests this instance will ever decide:
    each receives an equal share and later requests are refused (§50.8).
    With ``native``, a candidate that has a native examiner is tested in Elisa
    on the contract's packed stream: the same count rule, with the examiner's
    judge in place of ``agree``. ``sample`` must then draw from that stream.
    """

    def __init__(self, fit: Fitter, sample: Sampler, *, train: int, tolerance: float,
                 confidence: float, agree: Callable[[Any, Any], bool] = _equal,
                 screen: FeasibilityScreen | None = None,
                 history: AcquisitionHistory | None = None,
                 stages: Sequence[int] | None = None,
                 batch_limit: int | None = None, validation_cases: int | None = None,
                 known_decisions: int | None = None, native: NativeTests | None = None) -> None:
        if isinstance(train, bool) or not isinstance(train, int) or train < 1:
            raise ValueError("training needs at least one case")
        schedule = (train,) if stages is None else tuple(stages)
        if (not schedule or any(isinstance(n, bool) or not isinstance(n, int) or n < 1
                                for n in schedule) or schedule[-1] != train
                or any(a >= b for a, b in zip(schedule, schedule[1:]))):
            raise ValueError("training stages must strictly increase to train")
        if known_decisions is not None and (isinstance(known_decisions, bool) or not isinstance(known_decisions, int)
                                            or known_decisions < 1 or history is not None):
            raise ValueError("known decisions must be positive and exclude durable history")
        validate_batch_limit(batch_limit)
        validate_validation_cases(validation_cases)
        required_cases(tolerance, confidence)
        self.fit, self.sample, self.train, self.agree = fit, sample, train, agree
        self.tolerance, self.confidence = tolerance, confidence
        self.screen = screen
        self.history = history
        self.stages = schedule
        self.batch_limit = batch_limit
        self.validation_cases = validation_cases
        self.known_decisions = known_decisions
        self.native = native
        self.cache_hits = 0
        self.decisions = 0
        self._plans = DecisionPlans()
        self.labels = 0
        self.certified: dict[str, float] = {}

    def __call__(self, contract: Contract) -> Module | None:
        key = ticket = None
        index = self.decisions
        if self.history is not None:
            key = self.history.key(contract, self.tolerance, self.confidence,
                                   self.screen.confidence if self.screen is not None else None)
            if self.history.refused(key):
                self.cache_hits += 1
                return None
            index, ticket = self.history.reserve(key)
        planned = None
        if self.known_decisions is None:
            planned = self._plans.plan(self.confidence, index, len(self.stages), self.validation_cases, self.tolerance)
            level = decision_level(self.confidence, index) if planned is None else planned[0]
        elif index >= self.known_decisions:
            return None
        else:
            level = family_audit_alpha(self.confidence, self.known_decisions)
        self.decisions += 1
        if planned is None or self.validation_cases is None:
            level = level if len(self.stages) == 1 else family_audit_alpha(level, len(self.stages))
            whole = validation_plan(self.tolerance, level, self.validation_cases)
        else:
            whole = self.validation_cases, planned[1]
        if whole[1] < 0:
            return None
        training: list[tuple[Any, Any]] = []
        prefix = min(self.screen.cases, self.stages[0]) if self.screen is not None else 0
        if prefix >= 2:
            drawn = self.sample(contract, prefix)
            if drawn is not None:
                self.labels += len(drawn)
                training.extend(drawn)
            if len(training) != prefix:
                return None
            if self.screen is not None and self.screen.reject(
                    training, self.tolerance, index=index if self.history is not None else None):
                if self.history is not None and key is not None and ticket is not None:
                    assert self.screen.last is not None
                    self.history.remember(key, ticket, self.screen.last)
                return None
        for stage, size in enumerate(self.stages):
            remaining = size - len(training)
            if remaining > 0:
                drawn = self.sample(contract, remaining)
                if drawn is not None:
                    self.labels += len(drawn)
                    training.extend(drawn)
                if drawn is None or len(drawn) != remaining:
                    return None
            examples = training if len(training) == size else training[:size]
            fitted = self.fit(contract, [k for k, _ in examples], [v for _, v in examples])
            if fitted is None:
                continue
            count = len(fitted.builders) if isinstance(fitted, Ranked) else 1
            if not count:
                continue
            share = level if count == 1 else family_audit_alpha(level, count)
            cases, allowance = whole if share == level else validation_plan(
                self.tolerance, share, self.validation_cases)
            if allowance < 0:
                return None
            for rank in range(count):
                module = fitted.builders[rank]() if isinstance(fitted, Ranked) else fitted
                if module is None:
                    continue
                if module.manifest.contract != contract:
                    raise ValueError("the fitted expert does not have the requested contract")
                retain = self.train - len(training) if stage + 1 < len(self.stages) else 0
                admitted, observed = self._test(module, contract, cases, allowance, retain)
                if admitted is None:
                    return None
                if admitted:
                    self.certified[module.manifest.module_id] = self.tolerance
                    return module
                training.extend(observed)
        return None

    def _test(self, module: Module, contract: Contract, cases: int, allowance: int,
              retain: int) -> tuple[bool | None, Sequence[tuple[Any, Any]]]:
        """Freeze this candidate for one fresh test. Retain bounded drawn
        examples for fitting a later candidate only after this test returns."""
        if self.native is not None:
            examiner, stream = self.native.examiner(module, contract), self.native.stream(contract)
            if examiner is not None and stream is not None:
                start = stream.position
                tested = examiner.draw(stream, cases=cases, max_errors=allowance, batch_limit=self.batch_limit)
                self.labels += tested.drawn
                if tested.passed is not False or not retain:
                    return tested.passed, ()
                return False, stream.pairs(start, start + min(retain, tested.whole))

        def draw(count: int) -> Sequence[tuple[Any, Any]] | None:
            held = self.sample(contract, count)
            if held is not None:
                self.labels += len(held)
            return held

        result = loss_test(draw, lambda case: self.agree(
            _invoke(module, contract, case[0]), case[1]),
            cases=cases, max_errors=allowance, retain=retain,
            batch_limit=self.batch_limit)
        return result.passed, result.retained

    def rate(self, module: Module) -> float | None:
        """The certified error rate of an expert this acquirer admitted."""
        return self.certified.get(module.manifest.module_id)
