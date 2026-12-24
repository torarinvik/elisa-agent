"""Acquire and freshly certify a vote against an error target (§31.9).

Route errors may be arbitrarily dependent. The fresh cases must instead be
IID from the joint operating distribution, conditional on past observations.
Candidate plans and expert behavior must stay fixed during certification and
subsequent use; sampling and evaluation semantics are host responsibilities.

The search is ``EnsembleSearches::searched`` in ``native/public/certified_votes.elisa``, which an Elisa
program calls with routes and cases of its own. Here the functions of a Python caller are asked in its place.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from typing import Any

from nca.abi import Contract, Message, TypeId
from nca.evidence.redundancy import Vote, route_answers
from nca.held import Held
from nca.native import required
from nca.planner import Plan, output_type
from nca.runtime import Resolver
from nca.retention.certification import validate_batch_limit, validate_validation_cases
from nca.retention.history import AcquisitionHistory
from nca.retention.sampled import required_cases
from nca.retention.screening import certification_failed

VoteInputs = Mapping[TypeId, Message] | Sequence[Message]
VoteCase = tuple[VoteInputs, Any]


def _equal(answer: Any, target: Any) -> bool:
    return bool(answer == target)


@dataclass(frozen=True)
class CertifiedVote:
    routes: tuple[Plan, ...]
    tolerance: float
    level: float
    cases: int


@dataclass(frozen=True)
class VoteFailure:
    """First scored failure, delivered only after its candidate test closes.

    This observation may train later candidates; later tests need new draws,
    even when values coincide. Payloads and plan implementations follow the host's
    immutability/retention policy, just as ordinary runtime inputs do.
    """

    routes: tuple[Plan, ...]
    case: VoteCase
    vote: Vote
    level: float
    drawn: int
    controls: tuple[VoteCase, ...] = ()
    training: tuple[VoteCase, ...] = ()
    """Bounded drawn prefix, possibly including unscored final-batch cases.

    May overlap controls and case; consumers choose a source or deduplicate.
    Neither this selected prefix nor controls is an independent audit sample.
    """


def _checked_route(contract: Contract, route: Plan) -> Plan:
    if output_type(route) != contract.output:
        raise ValueError("acquired route has the wrong output type")
    return route


def _further(contract: Contract, acquire: Callable[[tuple[Plan, ...]], Plan | None],
             routes: tuple[Plan, ...]) -> Plan | None:
    route = acquire(routes)
    return None if route is None else _checked_route(contract, route)


def _revision(contract: Contract, propose: Callable[[int, tuple[VoteFailure, ...]], Sequence[Plan] | None],
              cap: int, failures: tuple[VoteFailure, ...]) -> tuple[Plan, ...] | None:
    proposed = propose(cap, failures)
    if proposed is None:
        return None
    routes = tuple(proposed)
    if not routes or len(routes) > cap:
        raise ValueError("revision must contain between one and its declared cap routes")
    return tuple(_checked_route(contract, route) for route in routes)


def _asked(contract: Contract, budget: int, resolver: Resolver | None, routes: Sequence[Plan],
           inputs: VoteInputs) -> tuple[list[Any], array[int]]:
    """What the routes answer to the inputs of a case, which must be those of the contract."""
    if isinstance(inputs, Mapping):
        fitting = (len(inputs) == len(contract.inputs) and set(inputs) == set(contract.inputs)
                   and all(key == message.type_id for key, message in inputs.items()))
    else:
        fitting = tuple(message.type_id for message in inputs) == contract.inputs
    if not fitting:
        raise ValueError("certification inputs do not match the requested contract")
    return route_answers(routes, inputs, budget, resolver)


def _failure(routes: tuple[Plan, ...], failed: Sequence[Any], level: float, drawn: int,
             controls: tuple[VoteCase, ...], training: tuple[VoteCase, ...]) -> VoteFailure:
    """The first case that failed, how many routes agreed about it, and what they answered if they did."""
    case, agreeing, *answer = failed
    return VoteFailure(routes, case, Vote(answer[0] if answer else None, agreeing, len(routes)), level, drawn,
                       controls, training)


class EnsembleSearch(Held,
                     settled=("batch_limit", "confidence", "counts", "retain_controls", "retain_training", "tolerance",
                              "validation_cases")):
    """Request routes until a declared vote size passes fresh certification.

    ``counts`` declares tested sizes (revision caps for ``revise``) before
    any cases are seen. Counts may repeat for same-size revisions. Each receives
    a share of this search's confidence level. ``budget`` is per route per
    evaluation, not a global compute bound. Route acquisition has its own
    training/compute budget supplied by the caller. Abstention counts as error,
    even if the target payload is None. No route independence is assumed.
    Optional history persists spending positions; it caches no refusals here.
    Calls on one object are serialized. Without history, constructing a new
    object starts a new confidence budget. Resolver behavior is part of the
    candidate's fixed evaluation semantics.
    Optional ``feedback`` receives one observed failure after each rejected
    test, including the last. It may inform later proposals or later searches;
    it must not mutate published experts or reuse that draw for certification.
    Callback errors propagate after already drawn labels have been charged.
    ``retain_controls`` bounds the scored successful prefix exposed alongside
    a rejection. These selected training controls are not fresh audit data;
    subsequent proposals still require independently drawn certification cases.
    ``retain_training`` additionally retains a bounded drawn prefix, including
    unscored cases in the rejected batch. It makes no extra label requests and
    exposes nothing from an admitted or incomplete test.
    ``batch_limit`` optionally caps certification draws, reducing unscored
    labels on rejection at the cost of more sampler calls.
    Optional ``validation_cases`` fixes a held-out size with a conservative
    binomial error cutoff chosen before proposal or sampling (§20.22). None
    retains zero-error admission. Observed errors of admitted votes generate
    no rejection feedback. Successful controls still precede the first error.
    """

    def __init__(self, *, counts: Sequence[int], tolerance: float, confidence: float,
                 budget: int, history: AcquisitionHistory | None = None,
                 resolver: Resolver | None = None, retain_controls: int = 0,
                 retain_training: int = 0, batch_limit: int | None = None,
                 validation_cases: int | None = None) -> None:
        sizes = tuple(counts)
        if (not sizes or any(isinstance(n, bool) or not isinstance(n, int) or n < 1 for n in sizes)
                or any(a > b for a, b in zip(sizes, sizes[1:]))):
            raise ValueError("ensemble counts must be positive and nondecreasing")
        if isinstance(budget, bool) or not isinstance(budget, int) or budget < 1:
            raise ValueError("per-route evaluation budget must be positive")
        if (isinstance(retain_controls, bool) or not isinstance(retain_controls, int)
                or retain_controls < 0):
            raise ValueError("retained control capacity must be nonnegative")
        if type(retain_training) is not int or retain_training < 0:
            raise ValueError("retained training capacity must be nonnegative")
        validate_batch_limit(batch_limit)
        validate_validation_cases(validation_cases)
        required_cases(tolerance, confidence)
        self.counts, self.tolerance, self.confidence = sizes, tolerance, confidence
        self.budget, self.history = budget, history
        self.resolver = resolver
        self.retain_controls = retain_controls
        self.retain_training = retain_training
        self.batch_limit = batch_limit
        self.validation_cases = validation_cases
        self._kernel = required("retaining")
        self._kept = self._kernel.open_search(
            dict(tolerance=tolerance, confidence=confidence, validation_cases=validation_cases or 0,
                 batch_limit=batch_limit or 0, known_decisions=0), array("q", sizes), retain_controls, retain_training)

    @property
    def decisions(self) -> int:
        """Searches begun."""
        return int(self._kernel.search_counts(self._kept)[0])

    @property
    def requests(self) -> int:
        """Requests for routes, or for whole revisions."""
        return int(self._kernel.search_counts(self._kept)[1])

    @property
    def labels(self) -> int:
        """Cases drawn."""
        return int(self._kernel.search_counts(self._kept)[2])

    @property
    def evaluations(self) -> int:
        """Votes held."""
        return int(self._kernel.search_counts(self._kept)[3])

    @property
    def tests(self) -> int:
        """Tests begun."""
        return int(self._kernel.search_counts(self._kept)[4])

    def __call__(self, contract: Contract,
                 acquire: Callable[[tuple[Plan, ...]], Plan | None],
                 sample: Callable[[int], Sequence[VoteCase] | None], *,
                 agree: Callable[[Any, Any], bool] = _equal,
                 feedback: Callable[[VoteFailure], None] | None = None) -> CertifiedVote | None:
        return self._search(contract, partial(_further, contract, acquire), sample, agree, feedback, False)

    def revise(self, contract: Contract,
               propose: Callable[[int, tuple[VoteFailure, ...]], Sequence[Plan] | None],
               sample: Callable[[int], Sequence[VoteCase] | None], *,
               agree: Callable[[Any, Any], bool] = _equal,
               feedback: Callable[[VoteFailure], None] | None = None) -> CertifiedVote | None:
        """Replace the whole candidate using earlier closed-test failures.

        Each call asks for a nonempty frozen family of at most the stage's
        declared count. Old plans are not changed or installed. The curriculum
        contains at most one counterexample per earlier stage of this search.
        ``requests`` counts family-proposal calls here, route calls in growing
        mode; the proposer owns and reports its training/resource costs.
        """
        return self._search(contract, partial(_revision, contract, propose), sample, agree, feedback, True)

    def _search(self, contract: Contract, propose: Callable[..., Any], sample: Callable[[int], Sequence[VoteCase] | None],
                agree: Callable[[Any, Any], bool], feedback: Callable[[VoteFailure], None] | None,
                revising: bool) -> CertifiedVote | None:
        index = -1
        if self.history is not None:
            index, _ = self.history.reserve(self.history.key(contract, self.tolerance, self.confidence, None))
        routes: list[Plan] = []
        # What the kernel asks and where it keeps the caller's objects, `VoteHeld`.
        caller = (routes, [], [], [], [], propose, sample, partial(_asked, contract, self.budget, self.resolver), agree,
                  _failure, feedback)
        try:
            found = self._kernel.search_votes(self._kept, caller, revising, index)
        except self._kernel.CertificationError as error:
            certification_failed(error)
        return CertifiedVote(tuple(routes), self.tolerance, found["level"], found["cases"]) if found["certified"] else None
