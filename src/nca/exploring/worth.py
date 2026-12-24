"""One worth for every action open at a moment (§87.1).

An answer, a test, a lesson and a look round are offered alike, each with what it is expected to pay now, what
it is expected to add to each later opportunity, its cost and its risk, in one unit that is the host's.
``Weighing`` orders the offers by worth among those within the limit on risk; a subclass may say itself what an
offer is worth, and that it is not to be taken. The estimates are the host's;
``nca.evidence.experiments.expected_test_gain`` gives one for the knowledge of a test.
"""
from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Sequence
from dataclasses import dataclass
from functools import cache, partial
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


def _worth_of(weighing: Weighing, offer: Callable[..., Offer], place: int, *amounts: float) -> float | None:
    """What a weighing of the caller's own says of the offer that ``offer`` gives for a place and its amounts."""
    return weighing.worth(offer(place, *amounts))


def _listed(offers: Sequence[Offer], place: int, *_: float) -> Offer:
    return offers[place]


def _named(names: Sequence[Hashable], place: int, *amounts: float) -> Offer:
    return Offer(names[place], *amounts)


@dataclass(frozen=True)
class Weighing(Held, decided=("permitted",)):
    """How offers are weighed: the ``opportunities`` still to come, which knowledge is counted over, and the
    ``risk_limit`` an action must be within whatever it is worth. A subclass that has a ``worth`` of its own is asked for
    it, once for every offer within the limit, wherever offers are weighed."""

    opportunities: float = 1.0
    risk_limit: float = 1.0

    def __post_init__(self) -> None:
        if not self.opportunities >= 0.0 or not 0.0 <= self.risk_limit <= 1.0:
            raise ValueError("opportunities are not negative, and the risk limit is a chance")

    def worth(self, offer: Offer) -> float | None:
        """``u + N·g − c − ρ·h``. A subclass may give another worth, or nothing for an offer that is not to be taken."""
        return kernel().offer_worth(offer.usefulness, offer.knowledge, offer.cost, offer.risk, offer.harm, self.opportunities)

    def asked(self, offer: Callable[..., Offer]) -> Callable[..., float | None] | None:
        """What the kernel asks for the worth of an offer: nothing where that is worked out by the rule. ``offer`` gives the
        offer for its place and its amounts."""
        return None if type(self).worth is Weighing.worth else partial(_worth_of, self, offer)

    def permitted(self, offers: Iterable[Offer]) -> list[Offer]:
        """The offers that may be taken, in the order given."""
        offers = list(offers)
        return list(map(offers.__getitem__, kernel().permitted_offers(offers, PARTS, self.opportunities, self.risk_limit,
                                                                      self.asked(partial(_listed, offers)))))

    def choose(self, offers: Iterable[Offer]) -> Offer | None:
        """The permitted offer of greatest worth, the first of those that tie; nothing where none is permitted."""
        offers = list(offers)
        place = kernel().worthiest_offer(offers, PARTS, self.opportunities, self.risk_limit, self.asked(partial(_listed, offers)))
        return None if place < 0 else offers[place]
