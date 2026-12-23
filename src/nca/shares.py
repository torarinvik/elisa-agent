"""Risk shares of the format's accounts, rounded towards safety (§19, §21.6).

Charges are rounded upward and floors downward, so every account computed in
binary64 still bounds the exact one.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from typing import Any

import numpy as np

from nca import native


def _asked(kernel: str, function: str, *risks: np.ndarray) -> Any:
    return getattr(native.required(kernel), function)(*risks)


# Numbers of these types are binary64 numbers already.
_EXACT = {float, np.float16, np.float32, np.float64}


def _above(risks: Sequence[float]) -> np.ndarray:
    """The risks in binary64, none of them below what was given."""
    nearest = np.asarray(risks, dtype=np.float64)
    if set(map(type, risks)) <= _EXACT:
        return nearest
    return np.asarray([math.nextafter(near, math.inf) if risk > near else near
                       for risk, near in zip(risks, nearest.tolist(), strict=True)], dtype=np.float64)


def _below(risks: Sequence[float]) -> np.ndarray:
    return -_above([-risk for risk in risks])


def _pair_shares(risks: Sequence[float]) -> list[float]:
    """Conservative pair shares without subtracting a risk from the total."""
    return list(_asked("decoding", "pair_shares", _above(risks)))


def pair_risk_upper(risks: Sequence[float]) -> float:
    """Upper bound on the unordered pair sum, capped at one."""
    values = _above(risks)
    if not np.isfinite(values).all() or (values < 0.0).any():
        return math.nan
    return float(_asked("stats", "pair_risk_upper", values))


def _markov_shares(risks: Sequence[float]) -> list[float]:
    return list(_asked("decoding", "markov_shares", _above(risks)))


def _combine_shares(shares: Sequence[float], within: Sequence[float]) -> list[float]:
    return list(_asked("decoding", "combine_shares", np.asarray(shares, dtype=np.float64), _above(within)))


def _detection_floors(risks: Sequence[float]) -> tuple[float, float]:
    markov, pairs = _asked("decoding", "detection_floors", _below(risks))
    return float(markov), float(pairs)
