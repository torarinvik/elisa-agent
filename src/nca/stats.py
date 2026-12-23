"""Confidence intervals for reported accuracies and paired differences, and
count tests against predicted probabilities. The kernel computes them; the
functions here check and convert what they are given."""

from __future__ import annotations

import math
from array import array
from decimal import ROUND_CEILING, Context, Decimal, localcontext
from numbers import Integral
from typing import Any, Sequence

import numpy as np

from nca import native

Z95 = 1.959963984540054


def _asked(function: str, *arguments: object) -> Any:
    return getattr(native.required("stats"), function)(*arguments)


def _below(value: Any) -> float:
    """The largest binary64 number that is no greater than a number of any kind."""
    nearest = float(value)
    return math.nextafter(nearest, -math.inf) if nearest > value else nearest


def _above(value: Any) -> float:
    nearest = float(value)
    return math.nextafter(nearest, math.inf) if nearest < value else nearest


def family_audit_alpha(total: float, audits: int) -> float:
    """Largest positive binary64 share no greater than ``total / audits``.

    Refuse when the mathematical share has no positive binary64 lower bound.
    """
    if (not math.isfinite(total) or not 0 < total < 1
            or isinstance(audits, bool) or not isinstance(audits, int) or audits < 1):
        raise ValueError("requires 0 < total < 1 and a positive integer audit count")
    try:
        return _asked("family_share", _below(total), audits.to_bytes((audits.bit_length() + 7) // 8, "little"))
    except native.required("stats").CountingError as error:
        raise ValueError("audit confidence allocation underflow") from error


class DecisionPlans:
    """``decision_plan`` for consecutive decisions, settled ``ahead`` at a time in one Elisa call and read from a
    table: the same levels and cutoffs, one crossing for many decisions."""

    def __init__(self, ahead: int = 16) -> None:
        if type(ahead) is not int or ahead < 1:
            raise ValueError("decisions planned ahead must be a positive integer")
        self._levels, self._cutoffs = array("d", [0.0]) * ahead, array("q", [0]) * ahead
        self._terms: tuple[float, int, int | None, float] | None = None
        self._first = 0

    def plan(self, confidence: float, index: int, stages: int, cases: int | None,
             tolerance: float) -> tuple[float, int] | None:
        """What ``decision_plan`` returns for these terms."""
        terms = (confidence, stages, cases, tolerance)
        place = index - self._first
        if terms != self._terms or not 0 <= place < len(self._cutoffs):
            if (type(cases) is not int or cases < 1 or cases >= 2**63 or type(index) is not int
                    or not 0 <= index or index + len(self._cutoffs) > 2**26 or type(stages) is not int
                    or not 1 <= stages <= 2**53 or type(confidence) is not float or not 1e-280 <= confidence < 1
                    or type(tolerance) is not float or not 0 < tolerance < 1):
                return decision_plan(confidence, index, stages, cases, tolerance)
            _asked("decision_cutoffs", confidence, index, stages, cases, tolerance, self._levels, self._cutoffs)
            self._terms, self._first, place = terms, index, 0
        cutoff = self._cutoffs[place]
        return None if cutoff == -2 else (self._levels[place], cutoff)


def decision_plan(confidence: float, index: int, stages: int, cases: int | None,
                  tolerance: float) -> tuple[float, int] | None:
    """Decision ``index``'s level, its share of ``confidence`` among ``(index + 1)(index + 2)`` shared among
    ``stages``, and the cutoff ``certified_cutoff`` gives a fixed test of ``cases`` at that level, in one Elisa call.

    ``None`` where an argument lies outside what it settles exactly; the caller then
    takes the same steps one at a time, which also name what is wrong with an argument.
    """
    if (type(cases) is not int or cases < 1 or cases >= 2**63 or type(index) is not int
            or not 0 <= index < 2**26 or type(stages) is not int or not 1 <= stages <= 2**53
            or type(confidence) is not float or not 1e-280 <= confidence < 1
            or type(tolerance) is not float or not 0 < tolerance < 1):
        return None
    level = array("d", [0.0])
    cutoff = _asked("decision_cutoff", confidence, (index + 1) * (index + 2), stages, cases, tolerance, level)
    return None if cutoff == -2 else (level[0], int(cutoff))


def wilson(successes: int, n: int, z: float = Z95) -> tuple[float, float]:
    """Wilson score interval for a binomial proportion."""
    if (not isinstance(successes, Integral) or not isinstance(n, Integral)
            or n < 0 or not 0 <= successes <= n):
        raise ValueError("requires integer counts 0 <= successes <= n")
    if not math.isfinite(z) or z < 0:
        raise ValueError("z must be finite and nonnegative")
    interval = _asked("rate_interval", int(successes), int(n), float(z))
    return interval["low"], interval["high"]


def paired_difference(first: Sequence[bool], second: Sequence[bool],
                      z: float = Z95) -> tuple[float, float, float]:
    """Mean of ``second − first`` over paired samples, with a normal-approximation interval.

    Requires at least two matched observations. The normal approximation can
    be unreliable for small samples or few discordant pairs.
    """
    if len(first) != len(second) or len(first) < 2:
        raise ValueError("paired inputs must have equal lengths of at least two")
    if not math.isfinite(z) or z < 0:
        raise ValueError("z must be finite and nonnegative")
    numbers = array("d", bytes(24))
    _asked("rate_difference", bytes(map(bool, first)), bytes(map(bool, second)), float(z), numbers)
    return numbers[0], numbers[1], numbers[2]


def format_interval(value: float, low: float, high: float) -> str:
    return f"{value:.4f} [{low:.4f}, {high:.4f}]"


def format_upper_bound(value: float, digits: int = 3) -> str:
    """Format a binary64 upper bound without rounding it down in decimal."""
    if digits < 1:
        raise ValueError("digits must be positive")
    if not math.isfinite(value):
        return str(value)
    with localcontext(Context(prec=digits, rounding=ROUND_CEILING)):
        return format(+Decimal.from_float(value), f".{digits}g")


def pair_gap_sum(values: Sequence[float], gap: int) -> float:
    """Estimate the sum of products for pairs separated by at least ``gap``."""
    if not isinstance(gap, Integral) or gap < 1:
        raise ValueError("gap must be a positive integer")
    risks = np.asarray(values, dtype=np.float64)
    if risks.ndim != 1 or not np.isfinite(risks).all() or (risks < 0).any():
        raise ValueError("values must be a one-dimensional sequence of finite nonnegative numbers")
    return 0.0 if gap >= len(risks) else _asked("pair_gap_sum", np.ascontiguousarray(risks), int(gap))


def binomial_cdf(k: int, n: int, r: float) -> float:
    """``P(Binomial(n, r) <= k)``."""
    if n < 0:
        raise ValueError("binomial trial count must be nonnegative")
    return _asked("count_most", k, n, float(r))


def clopper_pearson_upper(k: int, n: int, alpha: float) -> float:
    """Conservative numerical upper bound for the Clopper–Pearson limit.

    The exact limit is the largest ``r`` with ``P(Binomial(n, r) <= k)``
    at least ``alpha``. CDF comparisons round upward and the upper bisection
    endpoint is returned, under the IEEE assumptions of
    :func:`poisson_binomial_upper_bound`.
    """
    level = _audit_level(k, n, alpha)
    return 1.0 if k >= n else _asked("clopper_upper", int(k), int(n), level)


def _audit_level(k: int, n: int, alpha: float) -> float:
    """The level of an audit, rounded down, once its counts are found to fit."""
    if not isinstance(k, Integral) or not isinstance(n, Integral) or n < 0 or not 0 <= k <= n:
        raise ValueError("requires integer counts 0 <= k <= n")
    if not math.isfinite(alpha) or not 0 < alpha < 1 or _below(alpha) <= 0:
        raise ValueError("alpha must be strictly between zero and one")
    return _below(alpha)


def clopper_pearson_exceeds(k: int, n: int, alpha: float, threshold: float) -> bool:
    """Prove that the exact Clopper–Pearson limit exceeds ``threshold``.

    A false result is inconclusive; this is intended for safe early rejection.
    """
    _audit_level(k, n, alpha)
    level = _above(alpha)
    return level < 1.0 and _asked("rate_exceeds", int(k), int(n), level, _above(threshold))


def clopper_pearson_within(k: int, n: int, alpha: float, threshold: float) -> bool:
    """Prove the exact Clopper–Pearson limit is at most ``threshold``.

    A false result is inconclusive, so uncertain cases are not certified.
    """
    return _asked("rate_within", int(k), int(n), _audit_level(k, n, alpha), _below(threshold))


def certified_cutoff(cases: int, alpha: float, threshold: float) -> int:
    """The most errors among ``cases`` that ``clopper_pearson_within`` certifies, or -1 if not even none."""
    level, rate = _audit_level(0, cases, alpha), _below(threshold)
    if cases == 0 or not rate > 0:
        return -1
    return cases - 1 if rate >= 1 else _asked("certified_cutoff", int(cases), level, rate)


def poisson_binomial_tails(observed: int, probabilities: Sequence[float]) -> tuple[float, float]:
    """``P(X >= observed)`` and ``P(X <= observed)`` for ``X`` a sum of
    independent Bernoulli variables with the given probabilities (clipped to
    ``[0, 1]``). If each event's probability is only bounded above by its
    entry, the first is still a valid one-sided p-value for an excess."""
    tails = _asked("count_tails", observed, np.ascontiguousarray(probabilities, dtype=np.float64))
    return tails["least"], tails["most"]


def poisson_binomial_upper_bound(observed: int, probabilities: Sequence[float]) -> float:
    """Upward-rounded bound on the excess tail for independent Bernoulli events.

    Arithmetic assumes IEEE 754 binary64 operations rounded to nearest,
    gradual underflow, and a correctly rounded ``nextafter``. NaNs propagate.
    """
    given = np.asarray(probabilities)
    if given.ndim != 1 or given.dtype.kind not in "biuf":
        raise ValueError("probabilities must be a one-dimensional real sequence")
    low = high = np.ascontiguousarray(given, dtype=np.float64)
    if given.dtype.kind == "f" and given.dtype.itemsize > 8:
        low, high = np.nextafter(low, -np.inf), np.nextafter(low, np.inf)
    return _asked("count_above", observed, low, high)
