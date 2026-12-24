"""Certified acquisition of learned connectors (THEORY §20.9), decided in Elisa.

An acquirer for ``planner.gaps.repair`` built from any fitter and a source of
paired cases. For each requested contract it fits on training cases, then
draws fresh cases and admits only what passes a test on them. Across all
requests the probability of admitting any connector whose error rate exceeds
``tolerance`` is at most ``confidence`` (``NCA.zeroLoss_miss``,
``NCA.acquisition_sound``), assuming the fresh cases are independent draws from
the distribution of use. Each admitted connector carries ``tolerance`` as its
certified rate, for ``evidence.route_risk``. What generalizes is the fitter's
concern; the test only measures it.

The decision is ``CertifiedAcquirers::acquired`` in
``native/public/certified_acquiring.elisa``, which an Elisa program calls with a
learner of its own. Here the functions of a Python caller are asked in its place.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from types import MappingProxyType
from typing import Any

from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.held import Held
from nca.native import required
from nca.retention.certification import validate_batch_limit, validate_validation_cases
from nca.retention.history import AcquisitionHistory
from nca.retention.sampled import required_cases
from nca.retention.screening import FeasibilityScreen, certification_failed
from nca.retention.testing import NativeTests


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


_CONTRADICTED = 4
"""`RefusalReason`: the screen refuses the contract."""


def _equal(output: Any, label: Any) -> bool:
    return bool(output == label)


def _makers(fit: Fitter, contract: Contract, keys: Sequence[Hashable],
            labels: Sequence[Hashable]) -> tuple[Callable[[], Module | None], ...]:
    """The makers of what a fitter offers, best first."""
    fitted = fit(contract, keys, labels)
    if isinstance(fitted, Ranked):
        return fitted.builders
    return () if fitted is None else (lambda: fitted,)


def _tested(native: NativeTests, contract: Contract, batch_limit: int | None, module: Module, cases: int,
            max_errors: int, room: int) -> tuple[int, int, list[tuple[Any, Any]]] | None:
    """A candidate's test on its contract's native stream: the verdict (0 rejected, 1 admitted, 2 too few cases), the
    cases drawn, and up to ``room`` of them after a rejection. ``None`` where it has no native form."""
    examiner, stream = native.examiner(module, contract), native.stream(contract)
    if examiner is None or stream is None:
        return None
    start = stream.position
    tested = examiner.draw(stream, cases=cases, max_errors=max_errors, batch_limit=batch_limit)
    if tested.passed is False:
        return 0, tested.drawn, stream.pairs(start, start + min(room, tested.whole))
    return 1 if tested.passed else 2, tested.drawn, []


class CertifiedAcquirer(Held,
                        settled=("batch_limit", "confidence", "known_decisions", "screen", "stages", "tolerance", "train",
                                 "validation_cases")):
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
        self.screen, self.history, self.native = screen, history, native
        self.stages, self.batch_limit = schedule, batch_limit
        self.validation_cases, self.known_decisions = validation_cases, known_decisions
        self._kernel = required("retaining")
        self._screen = self._kernel.no_screen() if screen is None else screen._kept
        self._kept = self._kernel.open_acquirer(
            dict(tolerance=tolerance, confidence=confidence, validation_cases=validation_cases or 0,
                 batch_limit=batch_limit or 0, known_decisions=known_decisions or 0), array("q", schedule))

    @property
    def decisions(self) -> int:
        """New attempts."""
        return int(self._kernel.acquirer_counts(self._kept)[0])

    @property
    def labels(self) -> int:
        """Cases drawn."""
        return int(self._kernel.acquirer_counts(self._kept)[1])

    @property
    def cache_hits(self) -> int:
        """Refusals that the history already knew."""
        return int(self._kernel.acquirer_counts(self._kept)[2])

    @property
    def certified(self) -> Mapping[str, float]:
        """The certified error rate of each admitted expert."""
        return MappingProxyType({name.decode(): self.tolerance for name in self._kernel.acquirer_names(self._kept)})

    def __call__(self, contract: Contract) -> Module | None:
        key, index, ticket = b"", -1, ""
        if self.history is not None:
            key = self.history.key(contract, self.tolerance, self.confidence,
                                   None if self.screen is None else self.screen.confidence)
            if self.history.refused(key):
                self._kernel.acquirer_refused(self._kept)
                return None
            index, ticket = self.history.reserve(key)
        cases: list[tuple[Any, Any]] = []
        chosen: list[Module | None] = []
        # What the kernel asks and where it keeps the caller's objects, `AcquirerHeld`.
        caller = (contract, self.sample, partial(_makers, self.fit), cases, [], chosen, invoke_scoped, self.agree,
                  len(contract.inputs) != 1,
                  None if self.native is None else partial(_tested, self.native, contract, self.batch_limit),
                  (ValueError, "the fitted expert does not have the requested contract"),
                  None if self.screen is None else self.screen._asked(cases))
        try:
            outcome = self._kernel.decide_acquisition(self._kept, self._screen, caller, index)
        except self._kernel.CertificationError as error:
            certification_failed(error)
        if outcome["admitted"]:
            return chosen[0]
        if self.history is not None and outcome["reason"] == _CONTRADICTED:
            assert self.screen is not None and self.screen.last is not None
            self.history.remember(key, ticket, self.screen.last)
        return None

    def rate(self, module: Module) -> float | None:
        """The certified error rate of an expert this acquirer admitted."""
        return self.certified.get(module.manifest.module_id)
