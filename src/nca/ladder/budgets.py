"""Conservative binary64 sums and refinement risk allocation."""

from __future__ import annotations

from collections.abc import Sequence
import math

import numpy as np

from nca.ladder import _kernel


def _upper_sum(values: Sequence[float]) -> float:
    """Bound the exact sum of nonnegative binary64 inputs from above."""
    return float(_kernel("decoding").upper_sum(np.asarray(values, dtype=np.float64)))


def _lower_values(values: Sequence[float]) -> list[float]:
    """The values as binary64 numbers, none of them above what it stands for."""
    rounded = [float(value) for value in values]
    return [math.nextafter(number, 0.0) if number > value else number for number, value in zip(rounded, values)]


def _lower_sum(values: Sequence[float]) -> float:
    """Bound the exact sum of nonnegative inputs from below."""
    return float(_kernel("decoding").lower_sum(np.asarray(_lower_values(values), dtype=np.float64)))


def allocate_risk(bound: float, priorities: Sequence[float]) -> list[float]:
    """Allocate a current bound using possibly stale, nonnegative priorities.

    Priorities may be a Python sequence or a one-dimensional NumPy array.
    They guide refinement only; their age does not affect the total
    charge in exact arithmetic (THEORY 23.11). Zero priorities receive a
    uniform allocation. If every share underflows, one retains the bound;
    positive allocations are adjusted to cover the bound under binary64 arithmetic.
    """
    if not math.isfinite(bound) or bound < 0:
        raise ValueError("bound must be finite and nonnegative")
    if len(priorities) == 0:
        raise ValueError("risk allocation requires at least one item")
    shares: list[float] = list(_kernel("decoding").risk_shares_covering(bound, _priorities(priorities)))
    if not shares:
        raise ValueError("priorities must be finite and nonnegative")
    return shares


def _priorities(priorities: Sequence[float]) -> np.ndarray:
    values = np.asarray(priorities)
    if values.dtype.kind == "O" and any(value < 0 for value in values):
        # Converting a small negative number can lose its sign.
        raise ValueError("priorities must be finite and nonnegative")
    return np.asarray(values, dtype=np.float64)
