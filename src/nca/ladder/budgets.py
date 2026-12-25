"""Conservative binary64 sums and refinement risk allocation."""

from __future__ import annotations

from collections.abc import Sequence
import math

from nca.buffers import BELOW, doubles, flat
from nca.ladder import _kernel


def _upper_sum(values: Sequence[float]) -> float:
    """Bound the exact sum of nonnegative binary64 inputs from above."""
    return float(_kernel("decoding").upper_sum(flat(doubles(values))))


def _lower_values(values: Sequence[float]) -> list[float]:
    """The values as binary64 numbers, none of them above what it stands for."""
    lower: list[float] = doubles(values, BELOW).tolist()
    return lower


def _lower_sum(values: Sequence[float]) -> float:
    """Bound the exact sum of nonnegative inputs from below."""
    return float(_kernel("decoding").lower_sum(flat(doubles(values, BELOW))))


def allocate_risk(bound: float, priorities: Sequence[float]) -> list[float]:
    """Allocate a current bound using possibly stale, nonnegative priorities.

    Priorities are numbers in a row.
    They guide refinement only; their age does not affect the total
    charge in exact arithmetic (THEORY 23.11). Zero priorities receive a
    uniform allocation. If every share underflows, one retains the bound;
    positive allocations are adjusted to cover the bound under binary64 arithmetic.
    """
    if not math.isfinite(bound) or bound < 0:
        raise ValueError("bound must be finite and nonnegative")
    if len(priorities) == 0:
        raise ValueError("risk allocation requires at least one item")
    shares: list[float] = list(_kernel("decoding").risk_shares_covering(bound, flat(doubles(priorities, BELOW))))
    if not shares:
        raise ValueError("priorities must be finite and nonnegative")
    return shares
