"""Exploring on an allowance (§87.2).

``Exploring`` takes, at times, an action that is not the one of greatest worth, so that a low estimate can be
mended. What it gives up is paid from an allowance that grows by a fixed amount at every choice, so the sum
given up is bounded (87.2) and exploring never ends (87.3): an action wanted that the allowance does not yet
cover is waited for. Which action is explored is ordered by several signals, each trusted by what the actions it spoke for were found to pay above their estimates. The signals
and their meaning are the host's; ``Counts`` gives two that need only a record of what was taken.
"""
from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Mapping
from dataclasses import dataclass
from math import isfinite, sqrt

from nca.exploring.worth import Offer, Weighing

Signal = Callable[[Hashable], float]
"""How strongly an action's estimate is in doubt, between nought and one, given the action's name."""


@dataclass(frozen=True)
class Taken:
    """The offer taken, its worth as estimated, the gap paid for it, and each signal's share of its bonus."""

    offer: Offer
    worth: float
    gap: float
    shares: Mapping[str, float]


class Counts:
    """A record of what was taken and when, and two signals read off it."""

    def __init__(self, lasting: float = 50.0) -> None:
        if not lasting > 0.0:
            raise ValueError("how long a look lasts is positive")
        self.lasting, self.step = lasting, 0
        self.times: dict[Hashable, int] = {}
        self.last: dict[Hashable, int] = {}

    def note(self, name: Hashable) -> None:
        """Count one taking of an action."""
        self.step += 1
        self.times[name] = self.times.get(name, 0) + 1
        self.last[name] = self.step

    def seldom(self, name: Hashable) -> float:
        """One for an action never taken, falling with the root of how often it was."""
        return 1.0 / sqrt(1.0 + self.times.get(name, 0))

    def stale(self, name: Hashable) -> float:
        """One for an action never taken, else rising toward one with the takings since it last was."""
        if name not in self.last:
            return 1.0
        age = self.step - self.last[name]
        return age / (age + self.lasting)


class Exploring:
    """Choices by worth and bonus within an allowance.

    The allowance grows by ``rate`` at every choice up to ``cap``. ``signals`` are named; each starts at the
    trust ``trust``, which is in the unit of worth, and is never trusted below ``floor``. ``pace`` is how fast
    trust follows what explored actions paid; what exploring finds is often seldom and large, so a fast pace
    lets trust fall away before the first find.
    """

    def __init__(self, weighing: Weighing, signals: Mapping[str, Signal], *, rate: float, cap: float,
                 start: float = 0.0, trust: float = 1.0, floor: float = 0.05, pace: float = 0.02) -> None:
        if not all(isfinite(amount) and amount >= 0.0 for amount in (rate, cap, start, trust, floor)):
            raise ValueError("the allowance and the trusts are finite and not negative")
        if not 0.0 < pace <= 1.0:
            raise ValueError("the pace is a share above nought")
        self.weighing, self.signals = weighing, dict(signals)
        self.rate, self.cap, self.floor, self.pace = rate, cap, floor, pace
        self.allowance = min(start, cap)
        self.given_up = 0.0
        self.trust = dict.fromkeys(self.signals, max(trust, floor))

    def choose(self, offers: Iterable[Offer]) -> Taken | None:
        """The permitted offer of greatest worth and bonus, the one of greater worth of those that tie, where the
        allowance covers its gap, which is then paid; where it does not, the offer of greatest worth, the
        allowance being saved. Nothing where no offer is permitted."""
        taken = self.propose(offers)
        if taken is not None:
            self.commit(taken)
        return taken

    def covers(self, taken: Taken) -> bool:
        """Whether a pending proposal still fits at the next execution."""
        return 0.0 <= taken.gap <= min(self.allowance + self.rate, self.cap)

    def commit(self, taken: Taken) -> None:
        """Accrue once and charge once when the proposed choice actually starts."""
        if not self.covers(taken):
            raise ValueError("the proposed choice exceeds the current allowance")
        self.allowance = min(self.allowance + self.rate, self.cap) - taken.gap
        self.given_up += taken.gap

    def propose(self, offers: Iterable[Offer]) -> Taken | None:
        """Rank a prospective choice without changing the allowance or trust."""
        permitted = self.weighing.permitted(offers)
        if not permitted:
            return None
        worths = [self.weighing.worth(offer) for offer in permitted]
        top = max(worths)
        best: tuple[float, float, int, dict[str, float]] | None = None
        for place, (offer, worth) in enumerate(zip(permitted, worths, strict=True)):
            parts = {name: self.trust[name] * min(max(signal(offer.name), 0.0), 1.0)
                     for name, signal in self.signals.items()}
            ranked = (worth + sum(parts.values()), worth, -place, parts)
            if best is None or ranked[:3] > best[:3]:
                best = ranked
        assert best is not None
        _, worth, place, parts = best
        if top - worth > min(self.allowance + self.rate, self.cap):
            worth, place = top, -worths.index(top)
        gap = top - worth

        bonus = sum(parts.values())
        shares = {name: part / bonus for name, part in parts.items()} if bonus > 0.0 else dict.fromkeys(parts, 0.0)
        return Taken(permitted[-place], worth, gap, shares)

    def paid(self, taken: Taken, payment: float) -> None:
        """Say what an action taken turned out to be worth. Where a gap was paid for it, each signal's trust
        moves toward the surplus over its estimate, by its share of the bonus."""
        if taken.gap <= 0.0:
            return
        surplus = max(payment - taken.worth, 0.0)
        for name, share in taken.shares.items():
            moved = self.trust[name] + self.pace * share * (surplus - self.trust[name])
            self.trust[name] = max(moved, self.floor)
