"""Optional impossibility screen for deterministic acquisition (§20.16), decided in Elisa
(``native/public/certification.elisa``).

Equal keys must mean equal predictor inputs. ``separates(a, b)`` must imply
that no prediction agrees with both labels under the acquirer's agreement
rule. These are caller-supplied semantic assumptions, not inferred from Python
inequality. Hidden state and randomness must be represented in the inputs.
Fresh IID cases from the distribution of use are required, conditional on
past requests. This screen cannot establish learnability when it passes.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, NoReturn

from nca.held import Held
from nca.native import required


@dataclass(frozen=True)
class ScreenResult:
    cases: int
    pairs: tuple[tuple[int, int], ...]
    threshold: int | None
    level: Fraction

    @property
    def rejected(self) -> bool:
        return self.threshold is not None and len(self.pairs) >= self.threshold


def certification_failed(error: Any) -> NoReturn:
    """Raise what a decision's error means to a Python caller. What a caller's function raised comes by itself."""
    raise ValueError(_FAILURES.get(error.variant, "a case is an input and its label")) from error


_FAILURES = {"Setting": "invalid screen size, tolerance or test",
             "Exhausted": "audit confidence allocation underflow",
             "Reused": "screen decision indices must increase without reuse",
             "Impure": "invalid contradiction certificate"}


def _binary64(value: Fraction, side: float) -> float:
    """The nearest number to a rational, or the next on the given side of it where that is not its own."""
    nearest = float(value)
    return nearest if Fraction(nearest) == value or (nearest < value) == (side < value) else math.nextafter(nearest, side)


class FeasibilityScreen(Held, settled=("cases", "confidence"), decided=("reject",)):
    """Spend a separate false-discard budget over this object's lifetime.

    A good fixed deterministic predictor is discarded with probability at
    most ``confidence`` over any finite number of calls, under the module's
    assumptions. The default counter is in memory; resetting it starts a new
    budget. ``CertifiedAcquirer`` with history supplies durable indices instead.
    Calls must be serialized, as with CertifiedAcquirer.
    Prefixes that pass are reusable as training data, but never as the fresh
    final certification cases. The key and separation callbacks must be pure.
    """

    def __init__(self, *, cases: int, confidence: float,
                 key: Callable[[Any], Hashable],
                 separates: Callable[[Any, Any], bool]) -> None:
        if isinstance(cases, bool) or not isinstance(cases, int) or cases < 2:
            raise ValueError("screening needs at least two cases")
        if not 0 < confidence < 1:
            raise ValueError("screen confidence must be between zero and one")
        self.cases, self.confidence = cases, Fraction(confidence)
        self.key, self.separates = key, separates
        self._kernel = required("retaining")
        self._kept = self._kernel.open_screen(cases, _binary64(self.confidence, 0.0))

    @property
    def decisions(self) -> int:
        """The index of the next decision."""
        return int(self._kernel.screen_counts(self._kept)[0])

    @property
    def rejections(self) -> int:
        """The contracts refused."""
        return int(self._kernel.screen_counts(self._kept)[1])

    @property
    def last(self) -> ScreenResult | None:
        """What the last screening found."""
        row = self._kernel.screen_result(self._kept)
        if not row["cases"]:
            return None
        ends = iter(row["pairs"])
        return ScreenResult(row["cases"], tuple(zip(ends, ends, strict=True)),
                            None if row["threshold"] < 0 else row["threshold"], Fraction(row["level"].decode()))

    def _asked(self, cases: list[tuple[Any, Any]]) -> tuple[Any, ...]:
        """What the kernel asks of the screen's caller, `ScreenHeld`."""
        return cases, self.key, self.separates, {}

    def reject(self, cases: Sequence[tuple[Any, Any]], tolerance: float, *,
               index: int | None = None) -> bool:
        """Check a fixed-size fresh prefix; incomplete draws must not be tested.

        The caller chooses its size before observing it, at most ``cases``.
        Pair selection may depend on labels: disjointness gives a pathwise
        lower bound on *any* compatible predictor's errors, so no independence
        assumption about the selected pairs is made.

        An external ``index`` must come from a durable, non-reused reservation
        committed before drawing these cases; it can skip unused levels.
        """
        if not 0 < tolerance < 1:
            raise ValueError("invalid screen size or tolerance")
        if index is not None and (isinstance(index, bool) or not isinstance(index, int) or index < 0):
            raise ValueError("screen decision indices must increase without reuse")
        try:
            return bool(self._kernel.screen_cases(self._kept, self._asked(list(cases)), len(cases),
                                                  _binary64(Fraction(tolerance), 1.0), -1 if index is None else index))
        except self._kernel.CertificationError as error:
            certification_failed(error)
