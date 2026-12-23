"""What two failures among many cost together, rounded towards safety (§19)."""

from __future__ import annotations

import math
from collections.abc import Sequence

import numpy as np

from nca import native


# Numbers of these types are binary64 numbers already.
_EXACT = {float, np.float16, np.float32, np.float64}


def _above(risks: Sequence[float]) -> np.ndarray:
    """The risks in binary64, none of them below what was given."""
    nearest = np.asarray(risks, dtype=np.float64)
    if set(map(type, risks)) <= _EXACT:
        return nearest
    return np.asarray([math.nextafter(near, math.inf) if risk > near else near
                       for risk, near in zip(risks, nearest.tolist(), strict=True)], dtype=np.float64)


def pair_risk_upper(risks: Sequence[float]) -> float:
    """Upper bound on the unordered pair sum, capped at one."""
    values = _above(risks)
    if not np.isfinite(values).all() or (values < 0.0).any():
        return math.nan
    return float(native.required("stats").pair_risk_upper(values))
