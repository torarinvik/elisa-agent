"""The exact paired sign test in fractions, for comparison with the native one."""

import math
from collections.abc import Sequence
from fractions import Fraction


def sign_probability(current: Sequence[bool], candidate: Sequence[bool]) -> Fraction:
    """Exact paired sign-test tail, retaining ordering below float range.

    Both sequences must be aligned. Integer arithmetic avoids underflow in
    decisions; converting the returned fraction to float may still yield zero.
    """
    if len(current) != len(candidate):
        raise ValueError("paired outcomes must have equal lengths")
    wins = sum(c and not o for o, c in zip(current, candidate, strict=True))
    losses = sum(o and not c for o, c in zip(current, candidate, strict=True))
    n = wins + losses
    return Fraction(sum(math.comb(n, k) for k in range(wins, n + 1)), 2**n)


def sign_test(current: Sequence[bool], candidate: Sequence[bool], alpha: float) -> tuple[bool, float]:
    probability = sign_probability(current, candidate)
    return probability < alpha, float(probability)
