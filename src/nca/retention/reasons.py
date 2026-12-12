"""Why an expert surprises, and when a new one is due (§86.3, §86.4).

``PlasticityField`` says that a key needs something. ``reason`` says what, from a record of the key's cases:
noise calls for waiting, a prediction that was never right for a correction, a context another expert knows
for asking that expert, unfamiliar situations for more cases, a context nobody knows for a new expert beside
the old one, and a lasting change for a change in place. ``Cases`` keeps the record, and ``Due`` says when a
reason that calls for a new expert has held long enough. What is familiar and how other experts fare are the
host's to measure; nothing here makes an expert or admits one.
"""
from __future__ import annotations

import math
from collections import deque
from collections.abc import Hashable
from dataclasses import dataclass
from enum import Enum


class Reason(Enum):
    """Why a key surprises."""

    NONE = "none"
    NOISE = "noise"
    WRONG = "a wrong prediction"
    KNOWN_CONTEXT = "a known context"
    UNFAMILIAR = "something unfamiliar"
    UNKNOWN_CONTEXT = "an unknown context"
    LASTING_CHANGE = "a lasting change"


#: The reasons a new expert answers.
NEW = frozenset({Reason.UNKNOWN_CONTEXT, Reason.LASTING_CHANGE})


def _check_counts(earlier: int, latest: int) -> None:
    if any(type(count) is not int or count < 0 for count in (earlier, latest)):
        raise ValueError("case counts must be nonnegative integers")


@dataclass(frozen=True)
class Evidence:
    """What a key's cases show: how many earlier and latest cases there are and the share of each that failed,
    the share of the latest failures whose situations are familiar, and the least share of those failures that
    another installed expert fails, or ``None`` where none was tried."""

    earlier: int
    before: float
    latest: int
    recent: float
    familiar: float = 1.0
    elsewhere: float | None = None

    def __post_init__(self) -> None:
        shares = (self.before, self.recent, self.familiar, *(() if self.elsewhere is None else (self.elsewhere,)))
        _check_counts(self.earlier, self.latest)
        if not all(0.0 <= share <= 1.0 for share in shares):
            raise ValueError("shares must lie in [0, 1]")


@dataclass(frozen=True)
class Levels:
    """Where shares are told apart: failures up to ``low`` are few and from ``nearly`` on nearly all, ``half``
    divides familiar from unfamiliar, and ``delta`` bounds the false alarm probability for a single fixed comparison (§86.3)."""

    low: float = 0.2
    nearly: float = 0.8
    half: float = 0.5
    delta: float = 0.05

    def __post_init__(self) -> None:
        if not 0 <= self.low < self.nearly <= 1 or not 0 <= self.half <= 1:
            raise ValueError("require 0 <= low < nearly <= 1 and half in [0, 1]")
        if not 0 < self.delta < 1:
            raise ValueError("delta must lie in (0, 1)")

    def allowance(self, earlier: int, latest: int) -> float:
        """How far the latest share may lie above the earlier by chance alone."""
        _check_counts(earlier, latest)
        if not earlier or not latest:
            return math.inf
        return math.sqrt((1.0 / earlier + 1.0 / latest) * (-math.log(self.delta)) / 2.0)


def reason(evidence: Evidence, levels: Levels = Levels()) -> Reason:
    """The first reason of §86.3 that holds."""
    if not evidence.latest or evidence.recent <= levels.low:
        return Reason.NONE
    if not evidence.earlier:
        return Reason.WRONG
    if evidence.recent - evidence.before <= levels.allowance(evidence.earlier, evidence.latest):
        return Reason.NOISE if evidence.before <= levels.low else Reason.WRONG
    if evidence.elsewhere is not None and evidence.elsewhere <= levels.low:
        return Reason.KNOWN_CONTEXT
    if evidence.familiar < levels.half:
        return Reason.UNFAMILIAR
    return Reason.UNKNOWN_CONTEXT if evidence.recent < levels.nearly else Reason.LASTING_CHANGE


class Cases:
    """A record of each key's cases: the ``latest`` of them one by one, and counts of those before.

    A case passes from the latest to the earlier only while the latest do not fail more than chance allows, so
    that a change is not, by lasting, taken into the record it is measured against.
    """

    def __init__(self, latest: int = 50, levels: Levels = Levels()) -> None:
        if type(latest) is not int or latest < 1:
            raise ValueError("the number of latest cases must be positive")
        self.latest, self.levels = latest, levels
        self._latest: dict[Hashable, deque[tuple[bool, bool]]] = {}
        self._earlier: dict[Hashable, list[int]] = {}

    def note(self, key: Hashable, failed: bool, familiar: bool = True) -> None:
        """A case of a key failed or did not, in a situation that was familiar or was not."""
        latest = self._latest.setdefault(key, deque())
        latest.append((failed, familiar))
        if len(latest) > self.latest:
            gone, _ = latest.popleft()
            earlier = self._earlier.setdefault(key, [0, 0])
            shown = self.evidence(key)
            if shown.recent - shown.before <= self.levels.allowance(shown.earlier, shown.latest):
                earlier[0] += 1
                earlier[1] += gone

    def evidence(self, key: Hashable, elsewhere: float | None = None) -> Evidence:
        """What the record shows of a key, with how other experts fared on its latest failures if that is known."""
        latest, (count, failed) = self._latest.get(key, ()), self._earlier.get(key, (0, 0))
        failures = [familiar for failure, familiar in latest if failure]
        return Evidence(count, failed / count if count else 0.0, len(latest),
                        len(failures) / len(latest) if latest else 0.0,
                        sum(failures) / len(failures) if failures else 1.0, elsewhere)

    def settle(self, key: Hashable) -> None:
        """Start a key's record again, after something was admitted for it."""
        self._latest.pop(key, None)
        self._earlier.pop(key, None)


class Due:
    """Says when a new expert is due for a key (§86.4): when a reason that calls for one has held for ``windows``
    windows running."""

    def __init__(self, windows: int = 3) -> None:
        if type(windows) is not int or windows < 1:
            raise ValueError("the number of windows must be positive")
        self.windows = windows
        self._held: dict[Hashable, int] = {}

    def note(self, key: Hashable, why: Reason) -> bool:
        """Take in a window's reason for a key, and say whether a new expert is now due for it."""
        if why not in NEW:
            self.settle(key)
            return False
        self._held[key] = min(self.windows, self._held.get(key, 0) + 1)
        return self._held[key] >= self.windows

    def settle(self, key: Hashable) -> None:
        """Start the count again, after a new expert was made."""
        self._held.pop(key, None)
