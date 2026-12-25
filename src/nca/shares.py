"""What two failures among many cost together, rounded towards safety (§19)."""

from __future__ import annotations

from collections.abc import Sequence

from nca import native
from nca.buffers import ABOVE, doubles, flat


def pair_risk_upper(risks: Sequence[float]) -> float:
    """Upper bound on the unordered pair sum, capped at one."""
    return float(native.required("stats").pair_risk_upper(flat(doubles(risks, ABOVE))))
