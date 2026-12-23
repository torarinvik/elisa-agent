"""Verified answers (THEORY §41).

A verifier is any callable ``verify(*inputs, answer) -> bool`` checking a
route's answer against the route's inputs, with a miss rate ``m`` and a
false-rejection rate ``f``. ``answer_verified`` answers only accepted
answers, each with the bound ``m c / ((1 − c)(1 − f))`` of Theorem 41.1 in
place of the route's charge ``c``; ``verifier_rates`` estimates ``m`` and
``f`` on labeled answers.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Sequence
from typing import Any

from nca.abi import Module, TypeId
from nca.evidence.alternatives import Choice, _charge
from nca.cache import ResultCache
from nca.compile import compile_route
from nca.native import required
from nca.planner import Plan
from nca.router import outcome_flags
from nca.runtime import RiskLedger


def verified_bound(charge: float, miss: float, false_reject: float) -> float:
    """Theorem 41.1's bound on an accepted answer's error given the route's
    charge; 0 for an exact verifier (``miss == 0``), 1 when ``charge`` is
    not below 1."""
    return float(required("stats").evidence_verified_risk(charge, miss, false_reject))


def verifier_rates(accepted: Sequence[bool], correct: Sequence[bool],
                   beta: float) -> tuple[float, float]:
    """Clopper–Pearson upper bounds on the miss rate (accepted among wrong
    answers) and the false-rejection rate (rejected among right answers),
    holding together with probability at least ``1 − beta`` (§41.2)."""
    if len(accepted) != len(correct):
        raise ValueError("rates need one correctness flag per verdict")
    if not 0.0 < beta / 2 < 1.0:
        raise ValueError("the chance that a rate is above its bound lies strictly between 0 and 2")
    found = required("stats").evidence_verifier_rates(outcome_flags(accepted), outcome_flags(correct), beta)
    return found["miss"], found["false_reject"]


def answer_verified(plan: Plan, available: Sequence[TypeId], rows: Sequence[tuple[Any, ...]],
                    delta: float, verify: Callable[..., bool], miss: float,
                    false_reject: float, exact: Callable[[Module], bool] | None = None,
                    cache: ResultCache | None = None) -> list[Choice]:
    """Answer each row with the route's answer if ``verify(*row, answer)``
    accepts it and its verified bound is at most ``delta``; an uncertified
    ledger counts as charge 1."""
    ledgers = [RiskLedger() if exact is None else RiskLedger(exact) for _ in rows]
    answers = compile_route(plan, available)(rows, cache=cache, ledgers=ledgers)
    accepted = bytes(bool(verify(*row, answer)) for row, answer in zip(rows, answers, strict=True))
    chosen = required("judging").verified_answers(accepted, array("d", map(_charge, ledgers)), miss, false_reject, delta)
    return [Choice(None if place < 0 else answers[place], bound, 1)
            for place, bound in zip(chosen["answers"], chosen["bounds"], strict=True)]
