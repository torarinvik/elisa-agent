"""Replay trusted retained evaluations before committing proposed updates (§43.4).

The caller supplies all affected routes and the evaluator of proposed versions.
This checks finite retained cases; it neither installs updates nor certifies
population non-regression after adaptive reuse of those cases.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import cast

from nca.evidence import EVALUATION, Issuers, trusted
from nca.evidence.attestations import valid_record_evidence
from nca.memory import MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref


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
    rows = _validated_baselines(retained, issuers, max_cases=max_cases, columns=False)
    # With columns disabled every row is indexed on insertion.
    return cast(dict[str, dict[Ref, str]], rows)


_Baseline = dict[Ref, str] | tuple[tuple[Ref, ...], str]


def _indexed(row: _Baseline) -> dict[Ref, str]:
    return row if isinstance(row, dict) else dict(zip(*row, strict=True))


def _validated_baselines(retained: Sequence[Attestation], issuers: Issuers, *,
                         max_cases: int, columns: bool) -> dict[str, _Baseline]:
    """Keep native replay inputs in column order until a merge requires indexing."""
    frozen: dict[str, _Baseline] = {}
    cases = 0
    for attestation in tuple(retained):
        if attestation.kind != EVALUATION or not trusted(attestation, issuers):
            raise ValueError("replay requires trusted evaluation attestations")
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
        incoming: _Baseline
        if columns and type(bits) is str and identity not in frozen:
            incoming = records, bits
            count = len(set(records))
        else:
            incoming = dict(zip(records, bits, strict=True))
            count = len(incoming)
        if count != len(records):
            raise ValueError("invalid retained evaluation")
        if identity not in frozen:
            cases += count
            if cases > max_cases:
                raise ValueError("retained replay exceeds case budget")
            frozen[identity] = incoming
            continue
        baseline = frozen[identity] = _indexed(frozen[identity])
        for reference, bit in _indexed(incoming).items():
            if reference in baseline:
                if baseline[reference] != bit:
                    raise ValueError("trusted retained outcomes disagree")
                continue
            baseline[reference] = bit
            cases += 1
            if cases > max_cases:
                raise ValueError("retained replay exceeds case budget")
    return frozen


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
    frozen = baselines(retained, issuers, max_cases=max_cases)
    return ReplayGate(tuple(_score_route(memory, identity, baseline, evaluate, max_losses)
                            for identity, baseline in frozen.items()))


def _replay_limits(max_cases: int, max_losses: int) -> None:
    for value in (max_cases, max_losses):
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            raise ValueError("replay budgets must be nonnegative integers")


def _score_route(memory: MemoryBackend, identity: str, baseline: dict[Ref, str],
                 evaluate: Callable[[str, MemoryRecord], bool], max_losses: int) -> ReplayResult:
    references, bits = tuple(baseline), tuple(baseline.values())
    outcomes = []
    for reference in references:
        answer = evaluate(identity, memory.get(reference))
        if type(answer) is not bool:
            raise TypeError("replay evaluator must return a correctness boolean")
        outcomes.append(answer)
    losses = sum(old == "1" and not new for old, new in zip(bits, outcomes, strict=True))
    wins = sum(old == "0" and new for old, new in zip(bits, outcomes, strict=True))
    return ReplayResult(identity, references, tuple(outcomes), losses, wins, losses <= max_losses)
