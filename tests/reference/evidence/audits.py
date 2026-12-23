"""Bounds of verified answers and audits of reports as they were in Python, to compare the native ones with."""

from collections.abc import Sequence

from nca.evidence import Audit
from nca.stats import clopper_pearson_upper, poisson_binomial_upper_bound


def verified_bound(charge: float, miss: float, false_reject: float) -> float:
    """``nca.evidence.verification.verified_bound`` in Python."""
    if miss == 0.0:
        return 0.0
    if charge >= 1.0 or false_reject >= 1.0:
        return 1.0
    return min(1.0, miss * charge / ((1.0 - charge) * (1.0 - false_reject)))


def verifier_rates(accepted: Sequence[bool], correct: Sequence[bool], beta: float) -> tuple[float, float]:
    """``nca.evidence.verification.verifier_rates`` in Python."""
    wrong = [a for a, c in zip(accepted, correct, strict=True) if not c]
    right = [a for a, c in zip(accepted, correct, strict=True) if c]
    miss = clopper_pearson_upper(sum(wrong), len(wrong), beta / 2) if wrong else 1.0
    false_reject = clopper_pearson_upper(len(right) - sum(right), len(right), beta / 2) if right else 1.0
    return miss, false_reject


def audit(reports: Sequence[float], failures: Sequence[bool], independent: bool = True) -> Audit:
    """``nca.evidence.audit`` in Python."""
    failed, reported = sum(bool(failure) for failure in failures), float(sum(reports))
    if independent:
        chance = poisson_binomial_upper_bound(failed, list(reports))
    else:
        chance = 1.0 if failed == 0 else min(1.0, reported / failed)
    return Audit(len(reports), reported, failed, chance)
