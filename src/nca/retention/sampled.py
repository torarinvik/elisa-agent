"""Sampled admission on fresh retained cases (§43.7, Theorem 43.1).

Each decision draws ``m`` unused cases from every affected route's retained
pool and accepts only if the proposal loses none of them. Decision ``k`` spends
at most ``δ / ((k+1)(k+2))`` of the confidence budget, with downward-rounded
route shares. The sample count ``m`` conservatively covers an outward estimate
of ``-log(level)``
(``NCA.zeroLoss_log_upper``), so its cost depends on the tolerance, the confidence
and the decision count (logarithmically), never on how much evidence has been
retained. Cases are consumed once drawn, whatever the outcome, so no case
informs two decisions (``NCA.allocate_fresh``). If each route's pool is an
i.i.d. sample of its operating distribution, the probability that any
decision ever admits an update whose loss rate on an affected route exceeds
``ε`` is at most ``δ`` (``NCA.sampledGate_sound``).
"""

from __future__ import annotations

from array import array
from copy import deepcopy
from collections.abc import Callable, Collection, Iterator, Sequence
from dataclasses import dataclass
from itertools import count

from nca.evidence import Issuers, trusted
from nca.held import Held
from nca.memory import MemoryBackend, MemoryRecord
from nca.native import required
from nca.objects import Attestation, Ref
from nca.retention import _Baseline, _validated_baselines
from nca.stats import family_audit_alpha


def decision_level(confidence: float, index: int) -> float:
    """Downward-rounded share; refuse unrepresentable positive allocations."""
    if isinstance(index, bool) or not isinstance(index, int) or index < 0:
        raise ValueError("decision index must be a nonnegative integer")
    return family_audit_alpha(confidence, (index + 1) * (index + 2))


def required_cases(tolerance: float, level: float) -> int:
    """Conservative count from an outward estimate of ``-log(level) / -log(1 - tolerance)``.

    Integer-ratio ceiling avoids overflow and downward rounding in division.
    The logarithm bound assumes libm error is within one adjacent binary64
    value; compiler/libm fidelity remains an explicit numerical boundary.
    """
    if not 0 < tolerance < 1 or not 0 < level < 1:
        raise ValueError("tolerance and level must lie in (0, 1)")
    cases: int = required("retaining").required_cases(tolerance, level)
    if cases < 0:
        raise ValueError("tolerance and level need more cases than can be counted")
    return cases


def checked_seed(seed: int) -> int:
    """A seed of Elisa's generator."""
    if type(seed) is not int or not 0 <= seed < 2 ** 64:
        raise ValueError("a seed is a whole number from 0 below 2 ** 64")
    return seed


@dataclass(frozen=True)
class SampledRoute:
    identity: str
    records: tuple[Ref, ...]
    """The fresh cases drawn, baseline successes and failures alike."""
    losses: int
    """Drawn cases the proposal loses."""

    @property
    def accepted(self) -> bool:
        return self.losses == 0


@dataclass(frozen=True)
class SampledDecision:
    index: int | None
    """The decision's budget position, or ``None`` if nothing was drawn."""
    cases: int
    routes: tuple[SampledRoute, ...]
    insufficient: tuple[str, ...] = ()
    """Routes without ``cases`` unused records; their presence refuses."""

    @property
    def accepted(self) -> bool:
        return not self.insufficient and all(route.accepted for route in self.routes)


class SampledGate(Held, settled=("confidence", "tolerance"), decided=("drawn", "identities")):
    """Sequential sampled admission over durable retained evaluations.

    Pools are shuffled once, before any proposal, with ``seed``; ``add`` appends
    newly retained cases behind every cursor. The caller supplies every affected
    route, and pools must be i.i.d. samples of each route's operating
    distribution for the probability bound to apply.
    """

    def __init__(self, memory: MemoryBackend, retained: Sequence[Attestation],
                 issuers: Issuers, *, tolerance: float, confidence: float, seed: int,
                 max_cases: int) -> None:
        if not 0 < tolerance < 1 or not 0 < confidence < 1:
            raise ValueError("tolerance and confidence must lie in (0, 1)")
        self.tolerance, self.confidence = tolerance, confidence
        self._memory, self._issuers, self._max_cases = memory, issuers, max_cases
        if type(max_cases) is not int or max_cases < 0:
            raise ValueError("case budget must be a nonnegative integer")
        # Pools hold numbers for routes and records, whose names are kept here.
        self._routes: dict[str, int] = {}
        self._numbers: dict[Ref, int] = {}
        self._references: dict[int, Ref] = {}
        self._next, self._room = count(), 1024
        self._kernel = required("retaining")
        self._kept = self._kernel.open_pools(tolerance, confidence, max_cases, checked_seed(seed))
        self.add(retained)

    def add(self, retained: Sequence[Attestation]) -> None:
        """Append unseen trusted cases, shuffled, behind each route's cursor."""
        self._admit(_validated_baselines(retained, self._issuers, max_cases=self._max_cases))

    def bind_add(self, retained: Sequence[Attestation]) -> Callable[[], None]:
        """Bind a fixed evidence snapshot for repeated admission after withdrawal.

        Recheck the current trust policy, pool conflicts and freshness on every
        call. Changes to the source claims require a new binding.
        """
        snapshot = tuple(deepcopy(item) for item in retained)
        validated = _validated_baselines(snapshot, self._issuers, max_cases=self._max_cases)

        def admit() -> None:
            if not all(trusted(item, self._issuers) for item in snapshot):
                raise ValueError("replay requires trusted evaluation attestations")
            self._admit(validated)

        return admit

    def _admit(self, validated: dict[str, _Baseline]) -> None:
        named = dict(self._routes)
        routes, ends, numbers, right = array("q"), array("q"), array("q"), bytearray()
        for identity, baseline in validated.items():
            routes.append(named.setdefault(identity, len(named)))
            numbers.extend(map(self._number, baseline.references))
            right += baseline.right
            ends.append(len(numbers))
        try:
            self._kernel.admit(self._kept, routes, ends, numbers, right)
        except self._kernel.PoolError as error:
            raise ValueError("trusted retained outcomes disagree" if error.variant == "Disagree"
                             else "retained replay exceeds case budget") from None
        self._routes = named

    def _number(self, reference: Ref) -> int:
        number = self._numbers.get(reference)
        if number is None:
            number = self._numbers[reference] = next(self._next)
            self._references[number] = reference
        return number

    def _cases(self, identity: str, first: int, many: int) -> tuple[Ref, ...]:
        """Some of a route's records, in pool order."""
        numbers = self._kernel.pool_cases(self._kept, self._routes.get(identity, -1), first, many)
        return tuple(map(self._references.__getitem__, numbers))

    def _sizes(self, identity: str) -> tuple[int, int]:
        """How many cases of a route were drawn, and how many not."""
        drawn, unused = self._kernel.pool_sizes(self._kept, self._routes.get(identity, -1))
        return max(drawn, 0), max(unused, 0)

    def knows(self, identity: str) -> bool:
        """Whether trusted retained cases were ever added for ``identity``."""
        return identity in self._routes

    @property
    def identities(self) -> tuple[str, ...]:
        return tuple(self._routes)

    def drawn(self, identity: str) -> tuple[Ref, ...]:
        """Cases of ``identity`` already drawn, in draw order: no decision will
        use them again, so they are the first candidates for eviction."""
        return self._cases(identity, 0, self._sizes(identity)[0])

    def record_refs(self, *, drawn: bool) -> Iterator[Ref]:
        """Yield record references in route and pool order for eviction."""
        for identity in self._routes:
            yield from self.drawn(identity) if drawn else self._cases(identity, *self._sizes(identity))

    def withdraw_records(self, references: frozenset[Ref]) -> dict[str, int]:
        return self.withdraw(references)

    def withdraw(self, references: Collection[Ref]) -> dict[str, int]:
        """Remove cases from every pool, as forced deletion requires; returns
        the unused cases each route lost. Later draws come only from what
        remains unused (``NCA.withdraw_fresh``), so fewer cases can mean
        refusals for insufficient evidence, never acceptance without it."""
        lost = array("q", bytes(8 * len(self._routes)))
        gone = array("q", [self._numbers[reference] for reference in references if reference in self._numbers])
        self._kernel.withdraw(self._kept, gone, lost)
        if len(self._references) > self._room:
            # Forget the names that no pool mentions, each time as many again have come.
            self._references = {number: self._references[number] for number in self._kernel.pool_numbers(self._kept)}
            self._numbers = {reference: number for number, reference in self._references.items()}
            self._room = 2 * len(self._references) + 1024
        return {identity: many for identity, many in zip(self._routes, lost, strict=True) if many}

    def unused(self, identity: str) -> frozenset[Ref]:
        """Cases of ``identity`` no decision has drawn yet; proposals must not
        be trained on them (``NCA.allocate_skips_drawn``)."""
        return frozenset(self._cases(identity, *self._sizes(identity)))

    def remaining(self, identity: str) -> int:
        return self._sizes(identity)[1]

    def decide(self, identities: Sequence[str],
               loss: Callable[[str, MemoryRecord, bool], bool]) -> SampledDecision:
        """Admit a proposal only if fresh cases show no loss on any route.

        Refusal for insufficient evidence draws nothing and spends no budget.
        Otherwise cases are consumed before evaluation, so an error still
        retires them. ``loss(identity, record, baseline)`` says whether the
        proposal loses the case, given whether the baseline succeeded on it;
        the usual loss is ``baseline and not correct``, and a caller may count
        further losses (Theorem 43.1 holds for any fixed per-case loss).
        """
        affected = tuple(dict.fromkeys(identities))
        if not affected:
            return SampledDecision(None, 0, ())
        try:
            found = self._kernel.draw(self._kept, array("q", [self._routes.get(identity, -1) for identity in affected]))
        except self._kernel.PoolError:
            raise ValueError("no number of cases is known to show so small a loss rate") from None
        cases = found["cases"]
        if found["decision"] < 0:
            return SampledDecision(None, cases, (),
                                   tuple(identity for identity in affected if self.remaining(identity) < cases))
        drawn = {}
        for identity, route in ((identity, self._routes[identity]) for identity in affected):
            start = self._sizes(identity)[0] - cases
            drawn[identity] = (self._cases(identity, start, cases),
                               self._kernel.pool_marks(self._kept, route, start, cases))
        routes = []
        for identity, (records, right) in drawn.items():
            losses = 0
            for record, bit in zip(records, right, strict=True):
                lost = loss(identity, self._memory.get(record), bool(bit))
                if type(lost) is not bool:
                    raise TypeError("sampled loss must be a boolean")
                losses += lost
            routes.append(SampledRoute(identity, records, losses))
        return SampledDecision(found["decision"], cases, tuple(routes))
