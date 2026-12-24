"""Replay trusted retained evaluations before committing proposed updates (§43.4).

The caller supplies all affected routes and the evaluator of proposed versions.
This checks finite retained cases; it neither installs updates nor certifies
population non-regression after adaptive reuse of those cases.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from itertools import accumulate, chain
from typing import NamedTuple

from nca.evidence import EVALUATION, Issuers, trusted
from nca.evidence.attestations import valid_record_evidence
from nca.memory import MemoryBackend, MemoryRecord
from nca.native import required
from nca.objects import Attestation, Ref

_FLAGS, _DIGITS = bytes.maketrans(b"01", b"\x00\x01"), bytes.maketrans(b"\x00\x01", b"01")
_MOST = (1 << 63) - 1
_UNKNOWN = array("q")
_REFUSALS = {"Shape": "invalid retained evaluation", "Repeated": "invalid retained evaluation",
             "Disagree": "trusted retained outcomes disagree", "Budget": "retained replay exceeds case budget"}


@dataclass(frozen=True)
class ReplayResult:
    identity: str
    records: tuple[Ref, ...]
    outcomes: tuple[bool, ...]
    losses: int
    wins: int
    accepted: bool


@dataclass(frozen=True)
class ReplayGate:
    routes: tuple[ReplayResult, ...]

    @property
    def accepted(self) -> bool:
        return all(route.accepted for route in self.routes)


def baselines(retained: Sequence[Attestation], issuers: Issuers, *,
              max_cases: int) -> dict[str, dict[Ref, str]]:
    """Each route's trusted baseline bits by record, merged in first-seen order.

    Untrusted, malformed or conflicting assertions and more than ``max_cases``
    distinct route/record pairs are errors.
    """
    return {identity: dict(zip(row.references, row.right.translate(_DIGITS).decode("ascii"), strict=True))
            for identity, row in _validated_baselines(retained, issuers, max_cases=max_cases).items()}


class _Baseline(NamedTuple):
    """A route's distinct records and a byte for each, one where its outcome was right."""

    references: tuple[Ref, ...]
    right: bytes


class _EvaluationRow(NamedTuple):
    identity: str
    references: tuple[Ref, ...]
    bits: str


def _read_baseline(attestation: Attestation) -> _EvaluationRow:
    """Check the record evidence independently of a caller's changing trust policy."""
    claim = attestation.claim
    identity = claim.get("identity")
    raw = claim.get("records")
    records = tuple(raw) if isinstance(raw, (list, tuple)) else ()
    bits = claim.get("outcomes")
    if (
        not isinstance(identity, str)
        or not identity
        or identity.partition("#")[0] != attestation.subject
        or not isinstance(bits, str)
        or not valid_record_evidence(records, bits, claim.get("benchmark"))
    ):
        raise ValueError("invalid retained evaluation")
    return _EvaluationRow(identity, records, bits)


def _validated_baselines(retained: Sequence[Attestation], issuers: Issuers, *, max_cases: int) -> dict[str, _Baseline]:
    """Verify trust and record evidence before making any replay calls."""
    assertions = tuple(retained)
    if any(attestation.kind != EVALUATION or not trusted(attestation, issuers) for attestation in assertions):
        raise ValueError("replay requires trusted evaluation attestations")
    return _merge_baselines([_read_baseline(attestation) for attestation in assertions], max_cases=max_cases)


def _merge_baselines(rows: Sequence[_EvaluationRow], *, max_cases: int) -> dict[str, _Baseline]:
    """Each route's distinct cases, in the order of their first appearance."""
    numbers: dict[str, int] = {}
    routes = array("q", (numbers.setdefault(row.identity, len(numbers)) for row in rows))
    given = [_Baseline(row.references, row.bits.encode("ascii").translate(_FLAGS)) for row in rows]
    return dict(zip(numbers, _merge_cases(routes, given, len(numbers), max_cases), strict=True))


def _merge_cases(routes: array[int], rows: Sequence[_Baseline], count: int, max_cases: int,
                 standing: array[int] = _UNKNOWN) -> list[_Baseline]:
    """The cases of each route's rows, which Elisa merges; ``standing`` says of each case what is known already."""
    kernel = required("gating")
    references = rows[0].references if len(rows) == 1 else tuple(chain.from_iterable(row.references for row in rows))
    right = rows[0].right if len(rows) == 1 else b"".join(row.right for row in rows)
    try:
        merged = kernel.merge_evaluations(
            routes, array("q", accumulate(len(row.references) for row in rows)), references, right, count,
            standing, min(max_cases, _MOST))
    except kernel.GateError as error:
        raise ValueError(_REFUSALS[error.variant]) from None
    if len(rows) == count and len(merged["places"]) == len(references):
        # Every route has one row, and all of it.
        order = sorted(range(count), key=routes.__getitem__)
        return [rows[place] for place in order]
    first, found = 0, []
    for stop in merged["ends"]:
        places = merged["places"][first:stop]
        found.append(_Baseline(tuple(map(references.__getitem__, places)), bytes(map(right.__getitem__, places))))
        first = stop
    return found


def replay_gate(
    memory: MemoryBackend,
    retained: Sequence[Attestation],
    issuers: Issuers,
    evaluate: Callable[[str, MemoryRecord], bool],
    *,
    max_cases: int,
    max_losses: int = 0,
) -> ReplayGate:
    """Score proposed versions against each trusted baseline's durable records.

    Freeze/validate attestation metadata before callbacks; load records as scored.
    ``max_cases`` bounds distinct route/record pairs, not callback work, I/O
    bytes or runtime invocation cost. The
    evaluator must enforce its own resources/permissions and version selection.
    Callbacks must not install updates or repeat irreversible actions. Read
    permission is needed for memory access. Any error prevents a result;
    there is no partially accepted update. Empty families cover no old routes.
    """
    _replay_limits(max_cases, max_losses)
    frozen = _validated_baselines(retained, issuers, max_cases=max_cases)
    return ReplayGate(tuple(_score_route(memory, identity, baseline, evaluate, max_losses)
                            for identity, baseline in frozen.items()))


def _replay_limits(max_cases: int, max_losses: int) -> None:
    for value in (max_cases, max_losses):
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            raise ValueError("replay budgets must be nonnegative integers")


def _score_route(memory: MemoryBackend, identity: str, baseline: _Baseline,
                 evaluate: Callable[[str, MemoryRecord], bool], max_losses: int) -> ReplayResult:
    def judged(route: str, reference: Ref) -> bool:
        answer = evaluate(route, memory.get(reference))
        if type(answer) is not bool:
            raise TypeError("replay evaluator must return a correctness boolean")
        return answer

    scored = required("gating").score_route(judged, identity, baseline.references, baseline.right)
    losses, outcomes = scored["losses"], tuple(map(bool, scored["right"]))
    return ReplayResult(identity, baseline.references, outcomes, losses, scored["wins"], losses <= max_losses)
