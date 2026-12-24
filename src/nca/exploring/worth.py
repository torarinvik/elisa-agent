"""One worth for every action open at a moment (§87.1).

An answer, a test, a lesson and a look round are offered alike, each with what it is expected to pay now, what
it is expected to add to each later opportunity, its cost and its risk, in one unit that is the host's.
``Weighing`` orders the offers by worth among those within the limit on risk. The estimates are the host's;
``nca.evidence.experiments.expected_test_gain`` gives one for the knowledge of a test.
"""
from __future__ import annotations

from collections.abc import Hashable, Iterable
from dataclasses import dataclass
from functools import cache
from math import isfinite
from types import ModuleType

from nca import native
from nca.held import Held


PARTS = "usefulness", "knowledge", "cost", "risk", "harm", "name"
"""The parts of an offer, in the order in which the kernel knows them."""
UNSOUND = {"Infinite": "an offer is made in finite amounts",
           "Unsound": "knowledge, cost and harm are not negative, and risk is a chance"}
"""What is said of an offer that nobody can make, by the kernel's reasons."""


@cache
def kernel() -> ModuleType:
    """The compiled functions of choosing and exploring."""
    return native.required("choosing")


@dataclass(frozen=True)
class Offer:
    """An action: its ``usefulness`` now, the ``knowledge`` it adds to each later opportunity, its ``cost``,
    and its ``risk``, the chance of a ``harm``."""

    name: Hashable
    usefulness: float = 0.0
    knowledge: float = 0.0
    cost: float = 0.0
    risk: float = 0.0
    harm: float = 0.0

    def __post_init__(self) -> None:
        if not all(isfinite(amount) for amount in (self.usefulness, self.knowledge, self.cost, self.harm)):
            raise ValueError(UNSOUND["Infinite"])
        if self.knowledge < 0.0 or self.cost < 0.0 or self.harm < 0.0 or not 0.0 <= self.risk <= 1.0:
            raise ValueError(UNSOUND["Unsound"])


@dataclass(frozen=True)
class Weighing(Held, decided=("permitted", "worth")):
    """How offers are weighed: the ``opportunities`` still to come, which knowledge is counted over, and the
    ``risk_limit`` an action must be within whatever it is worth."""

    opportunities: float = 1.0
    risk_limit: float = 1.0

    def __post_init__(self) -> None:
        if not self.opportunities >= 0.0 or not 0.0 <= self.risk_limit <= 1.0:
            raise ValueError("opportunities are not negative, and the risk limit is a chance")

    def worth(self, offer: Offer) -> float:
        """``u + N·g − c − ρ·h``."""
        return kernel().offer_worth(offer.usefulness, offer.knowledge, offer.cost, offer.risk, offer.harm, self.opportunities)

    def permitted(self, offers: Iterable[Offer]) -> list[Offer]:
        """The offers within the limit on risk, in the order given."""
        offers = list(offers)
        return list(map(offers.__getitem__, kernel().permitted_offers(offers, PARTS, self.risk_limit)))

    def choose(self, offers: Iterable[Offer]) -> Offer | None:
        """The permitted offer of greatest worth, the first of those that tie; nothing where none is permitted."""
        offers = list(offers)
        place = kernel().worthiest_offer(offers, PARTS, self.opportunities, self.risk_limit)
        return None if place < 0 else offers[place]
