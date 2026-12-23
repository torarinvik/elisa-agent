"""Self-regulating plasticity over (piece, region) keys (§43.8).

The field records, for each caller-chosen key, a plasticity in ``[0, 1]``
updated from two observed signals in ``[0, 1]``: *surprise* (for example a
failure rate, refuted calibration or detected shift in that region) raises it,
*stability* (for example use-weighted dependents or attestation strength)
damps it. A pluggable regulator performs the update; the default smooths toward
``surprise · (1 - stability)``, staying in ``[0, 1]`` and moving at most its rate
per observation (``NCA.smooth_unit``, ``NCA.smooth_step``). Keys open at
``open_at`` and close at ``close_at`` (hysteresis), so a key cannot flip back
in fewer than ``(open_at - close_at) / rate`` observations
(``NCA.hysteresis_gap``). ``allocate`` divides an acquisition budget among open
keys in proportion to plasticity, and ``settle`` closes a key once the gate
admits a change for it.

Beside this permission to change a key in place, the field keeps the key's *need* (§86.1): the same update with
the stability left out, opened and closed by the same thresholds. Under exact exponential smoothing, permission never passes need
(``NCA.permission_le_need``), and constant surprise above the opening threshold eventually opens need
(``NCA.need_passes``). ``asked`` says what a key then calls for: a change in place where it is open, and
something beside it, a correction, an adapter or a new expert, where it is needed and shut.

The field only directs where proposals are made. Whether a change is admitted
is the gate's decision, and Theorem 43.1 holds for any proposal rule, so no
regulator, learned or contributed, can weaken non-regression. Pieces never
report their own plasticity; callers derive signals from ledgers and audits.
The state is a kernel's, in binary64. A field given ``Fraction``s for its rate or thresholds keeps exact rationals
instead, in Python.
"""

from __future__ import annotations

from collections.abc import Hashable
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from types import ModuleType
from typing import Any, Final, Protocol

from nca.retention import reference


Real = float | Fraction


class Regulator(Protocol):
    def __call__(self, plasticity: Real, surprise: Real, stability: Real) -> Real:
        """The next plasticity, in ``[0, 1]``."""
        ...


@dataclass(frozen=True)
class Smoothing:
    """Exponential smoothing toward ``surprise · (1 - stability)``."""

    rate: Real = 0.2

    def __post_init__(self) -> None:
        if not 0 < self.rate <= 1:
            raise ValueError("smoothing rate must lie in (0, 1]")

    def __call__(self, plasticity: Real, surprise: Real, stability: Real) -> Real:
        return (1 - self.rate) * plasticity + self.rate * (surprise * (1 - stability))


class Asked(Enum):
    """What a key calls for (§86.2)."""

    NOTHING = "nothing"
    CHANGE = "a change in place"
    BESIDE = "something beside it"


def _unit(value: Real, name: str) -> Real:
    if not 0 <= value <= 1:
        raise ValueError(f"{name} must lie in [0, 1]")
    return value


class PlasticityField:
    """Per-key plasticity with hysteresis; unseen keys start closed at ``initial``."""

    def __init__(self, regulator: Regulator | None = None, *, open_at: Real = 0.6,
                 close_at: Real = 0.3, initial: Real = 0) -> None:
        if not 0 <= close_at < open_at <= 1:
            raise ValueError("thresholds need 0 <= close_at < open_at <= 1")
        self.regulator = regulator if regulator is not None else Smoothing()
        self.open_at: Final = open_at
        self.close_at: Final = close_at
        self.initial: Final = _unit(initial, "initial plasticity")
        if initial > close_at:
            raise ValueError("initial plasticity must not exceed close_at")
        # The kernel smooths; what another regulator answers is only kept there.
        self._smooths = type(self.regulator) is Smoothing
        rate = self.regulator.rate if type(self.regulator) is Smoothing else 1
        exact = any(isinstance(value, Fraction) for value in (open_at, close_at, initial, rate))
        self._kernel: ModuleType = reference if exact else reference.kernel()
        self._kept = self._kernel.open_plasticity(open_at, close_at, initial, rate)
        self._numbers: dict[Hashable, int] = {}

    def _state(self, key: Hashable) -> Any:
        return self._kernel.plasticity_of(self._kept, self._numbers.get(key, -1))

    def observe(self, key: Hashable, surprise: Real, stability: Real) -> Real:
        """Update ``key`` from one observation window; returns its plasticity."""
        surprise, stability = _unit(surprise, "surprise"), _unit(stability, "stability")
        if self._smooths:
            return self._kernel.observe(self._kept, self._number(key), surprise, stability)
        before = self._state(key)
        value = _unit(self.regulator(before["plasticity"], surprise, stability), "regulated plasticity")
        need = _unit(self.regulator(before["need"], surprise, 0), "regulated need")
        self._kernel.regulate(self._kept, self._number(key), value, need)
        return value

    def _number(self, key: Hashable) -> int:
        return self._numbers.setdefault(key, len(self._numbers))

    def settle(self, key: Hashable) -> None:
        """Close ``key`` and reset it to the initial plasticity after the gate
        admits a change for it; reopening needs ``(open_at - close_at) / rate``
        further observations (``NCA.reopen_after_settle``)."""
        self._kernel.settle(self._kept, self._number(key))

    def need(self, key: Hashable) -> Real:
        return self._state(key)["need"]

    def is_needed(self, key: Hashable) -> bool:
        return self._state(key)["needed"]

    def asked(self, key: Hashable) -> Asked:
        """What the key calls for now."""
        if not self.is_needed(key):
            return Asked.NOTHING
        return Asked.CHANGE if self.is_open(key) else Asked.BESIDE

    def plasticity(self, key: Hashable) -> Real:
        return self._state(key)["plasticity"]

    def is_open(self, key: Hashable) -> bool:
        return self._state(key)["open"]

    def allocate(self, budget: int) -> dict[Hashable, int]:
        """Split ``budget`` attempts over open keys in proportion to plasticity,
        by largest remainder with ties in first-observed order."""
        if isinstance(budget, bool) or not isinstance(budget, int) or budget < 0:
            raise ValueError("budget must be a nonnegative integer")
        granted = self._kernel.allocate(self._kept, budget)
        return {key: count for key, count in zip(self._numbers, granted, strict=True) if count >= 0}
