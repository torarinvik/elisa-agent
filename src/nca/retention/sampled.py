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
from collections.abc import Callable, Collection, Iterable, Iterator, Sequence
from dataclasses import dataclass
from itertools import accumulate, chain

from nca.evidence import Issuers, trusted
from nca.held import Held
from nca.memory import MemoryBackend, MemoryRecord
from nca.native import required
from nca.objects import Attestation, Ref
from nca.retention import _Baseline, _validated_baselines
from nca.stats import family_audit_alpha


# The most cases that a gate counts.
_MOST = 2**63 - 1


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


def packed(names: Iterable[str]) -> tuple[bytes, array[int]]:
    """Names one after another, and where each ends."""
    return joined([name.encode() for name in names])


def joined(rows: Sequence[bytes]) -> tuple[bytes, array[int]]:
    """Rows one after another, and where each ends."""
    return b"".join(rows), array("q", accumulate(map(len, rows)))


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
        self._kernel = required("retaining")
        self._kept = self._kernel.open_gate(tolerance, confidence, min(max_cases, _MOST), checked_seed(seed))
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
        columns = validated.values()
        try:
            self._kernel.gate_add(self._kept, *packed(validated), array("q", accumulate(len(each.references) for each in columns)),
                                  *packed(chain.from_iterable(each.references for each in columns)),
                                  b"".join(each.right for each in columns))
        except self._kernel.SampledGateError as error:
            raise ValueError("trusted retained outcomes disagree" if error.variant == "Disagree"
                             else "retained replay exceeds case budget") from None

    def knows(self, identity: str) -> bool:
        """Whether trusted retained cases were ever added for ``identity``."""
        return bool(self._kernel.gate_knows(self._kept, identity))

    @property
    def identities(self) -> tuple[str, ...]:
        return tuple(self._kernel.gate_routes(self._kept))

    def drawn(self, identity: str) -> tuple[Ref, ...]:
        """Cases of ``identity`` already drawn, in draw order: no decision will
        use them again, so they are the first candidates for eviction."""
        return tuple(self._kernel.gate_drawn(self._kept, identity))

    def record_refs(self, *, drawn: bool) -> Iterator[Ref]:
        """Record references in route and pool order, for eviction."""
        read = self._kernel.gate_drawn if drawn else self._kernel.gate_unused
        return chain.from_iterable(read(self._kept, identity) for identity in self.identities)

    def withdraw_records(self, references: frozenset[Ref]) -> dict[str, int]:
        return self.withdraw(references)

    def withdraw(self, references: Collection[Ref]) -> dict[str, int]:
        """Remove cases from every pool, as forced deletion requires; returns
        the unused cases each route lost. Later draws come only from what
        remains unused (``NCA.withdraw_fresh``), so fewer cases can mean
        refusals for insufficient evidence, never acceptance without it."""
        lost = self._kernel.gate_withdraw(self._kept, *packed(references))
        return {identity: many for identity, many in zip(self.identities, lost, strict=True) if many}

    def unused(self, identity: str) -> frozenset[Ref]:
        """Cases of ``identity`` no decision has drawn yet; proposals must not
        be trained on them (``NCA.allocate_skips_drawn``)."""
        return frozenset(self._kernel.gate_unused(self._kept, identity))

    def remaining(self, identity: str) -> int:
        return int(self._kernel.gate_remaining(self._kept, identity))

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
        # As they were drawn, whatever ``loss`` does to the gate.
        drawn: dict[str, list[Ref]] = {identity: [] for identity in affected}

        def judged(identity: str, reference: Ref, right: bool) -> bool:
            lost = loss(identity, self._memory.get(reference), right)
            if type(lost) is not bool:
                raise TypeError("sampled loss must be a boolean")
            drawn[identity].append(reference)
            return lost

        try:
            found = self._kernel.gate_decide(self._kept, judged, *packed(affected))
        except self._kernel.SampledGateError:
            raise ValueError("no number of cases is known to show so small a loss rate") from None
        cases, losses = found["cases"], dict(zip(affected, found["losses"], strict=True))
        if found["decision"] < 0:
            return SampledDecision(None, cases, (), tuple(identity for identity, lost in losses.items() if lost < 0))
        return SampledDecision(found["decision"], cases, tuple(
            SampledRoute(identity, tuple(drawn[identity]), lost) for identity, lost in losses.items()))
