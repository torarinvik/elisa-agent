"""Exploring on an allowance (§87.2).

``Exploring`` takes, at times, an action that is not the one of greatest worth, so that a low estimate can be
mended. What it gives up is paid from an allowance that grows by a fixed amount at every choice, so the sum
given up is bounded (87.2) and exploring never ends (87.3): an action wanted that the allowance does not yet
cover is waited for. Which action is explored is ordered by several signals, each trusted by what the actions it spoke for were found to pay above their estimates. The signals
and their meaning are the host's; ``Counts`` gives two that need only a record of what was taken.
"""
from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from itertools import repeat
from math import isfinite
from typing import Any, Final

from nca.exploring.worth import PARTS, Offer, Weighing, _listed, kernel
from nca.held import Held, Reported

Signal = Callable[[Hashable], float]
"""How strongly an action's estimate is in doubt, between nought and one, given the action's name."""


@dataclass(frozen=True)
class Taken:
    """The offer taken, its worth as estimated, the gap paid for it, and each signal's share of its bonus."""

    offer: Offer
    worth: float
    gap: float
    shares: Mapping[str, float]


def _made(offer: Callable[[int], Offer], place: int, *_: float) -> Offer:
    return offer(place)


class Counts:
    """A record of what was taken and when, and two signals read off it."""

    def __init__(self, lasting: float = 50.0) -> None:
        if not lasting > 0.0:
            raise ValueError("how long a look lasts is positive")
        self.lasting = lasting
        self._numbers: dict[Hashable, int] = {}
        self._kernel = kernel()
        self._looks = self._kernel.open_looks()

    @property
    def step(self) -> int:
        """How many takings were counted."""
        return self._kernel.look_step(self._looks)

    @property
    def times(self) -> Mapping[Hashable, int]:
        """How often each action was taken."""
        return Reported(zip(self._numbers, self._kernel.look_rows(self._looks)[::2]))

    @property
    def last(self) -> Mapping[Hashable, int]:
        """The taking at which each action was last the one."""
        return Reported(zip(self._numbers, self._kernel.look_rows(self._looks)[1::2]))

    def note(self, name: Hashable) -> None:
        """Count one taking of an action."""
        self._kernel.note_look(self._looks, self._numbers.setdefault(name, len(self._numbers)))

    def seldom(self, name: Hashable) -> float:
        """One for an action never taken, falling with the root of how often it was."""
        return self._kernel.seldom(self._looks, self._numbers.get(name, -1))

    def stale(self, name: Hashable) -> float:
        """One for an action never taken, else rising toward one with the takings since it last was."""
        return self._kernel.stale(self._looks, self._numbers.get(name, -1), self.lasting)


class Exploring(Held, settled=("cap", "floor", "pace", "rate"), decided=("commit", "covers", "propose")):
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
        self.rate: Final = rate
        self.cap: Final = cap
        self.floor: Final = floor
        self.pace: Final = pace
        self._kernel = kernel()
        self._kept = self._kernel.open_allowance(rate, cap, floor, pace, start, trust, len(self.signals))

    @property
    def allowance(self) -> float:
        """What may be given up now, before the next choice adds to it."""
        return self._kernel.allowance_state(self._kept)[0]

    @property
    def given_up(self) -> float:
        """What was given up in all."""
        return self._kernel.allowance_state(self._kept)[1]

    @property
    def trust(self) -> Mapping[str, float]:
        """How far each signal is trusted."""
        return Reported(zip(self.signals, self._kernel.allowance_state(self._kept)[2:], strict=True))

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
        return self._kernel.covers(self._kept, taken.gap)

    def commit(self, taken: Taken) -> None:
        """Accrue once and charge once when the proposed choice actually starts."""
        if not self.covers(taken):
            raise ValueError("the proposed choice exceeds the current allowance")
        self._kernel.commit(self._kept, taken.gap)

    def propose(self, offers: Iterable[Offer]) -> Taken | None:
        """Rank a prospective choice without changing the allowance or trust."""
        offers = list(offers)
        return self._taken(self._kernel.propose_offers(self._kept, offers, PARTS, tuple(self.signals.values()), self.weighing.opportunities,
                                                       self.weighing.risk_limit, self.weighing.asked(partial(_listed, offers))),
                           offers.__getitem__)

    def weigh(self, names: Sequence[Hashable], terms: array[float], offer: Callable[[int], Offer]) -> Taken | None:
        """Rank offers that are given by their names and terms. ``offer`` makes the one at a place."""
        return self._taken(self._kernel.propose(self._kept, list(names), terms, tuple(self.signals.values()), self.weighing.opportunities,
                                                self.weighing.risk_limit, self.weighing.asked(partial(_made, offer))), offer)

    def _taken(self, found: Mapping[str, Any], offer: Callable[[int], Offer]) -> Taken | None:
        if found["place"] < 0:
            return None
        return Taken(offer(found["place"]), found["worth"], found["gap"],
                     dict(zip(self.signals, found["shares"], strict=True)))

    def paid(self, taken: Taken, payment: float) -> None:
        """Say what an action taken turned out to be worth. Where a gap was paid for it, each signal's trust
        moves toward the surplus over its estimate, by its share of the bonus."""
        shares = array("d", map(taken.shares.get, self.signals, repeat(0.0)))
        self._kernel.pay_signals(self._kept, taken.gap, taken.worth, shares, payment)
