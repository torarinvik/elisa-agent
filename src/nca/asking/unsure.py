"""Asking while unsure as a concept of the thinking frame, and the record that grows by it (§76.13, §76.14)."""
from __future__ import annotations

from array import array
from collections.abc import Hashable, Mapping, Sequence
from typing import Any

import numpy as np

from nca import native
from nca.abi import Request
from nca.asking.readings import Promise, Reading, Sureness, Trust
from nca.asking.record import LIMIT, OVER, Askings, Inquiry, Worth, refuse_own, refusing, stated, states, uses_of
from nca.memory.working import WorkingMemory
from nca.thinking import Opinion


_WEIGHED_BY = frozenset(("offer", "answer", "of", "had", "charged"))
"""The methods of a worth that a decision asks."""


class Learning:
    """A record that grows by the askings made from it (§76.14).

    The worth it gives is that of the record as it stands, worked out again once ``every`` further askings
    have been recorded. An asking recorded fewer than ``tries`` times at a place with the best chance in a
    band is tried: made whatever the answers' chances, which by 76.14 gives up at most the charge; ``tries``
    is one number for every asking or gives each asking its own, an asking left out being tried never. Given
    a ``Sureness``, the askings also teach how sure to be (§76.16), and the worth is of the chances so read.

    ``limit`` gives, for an asking that may be made only so often, how many times an inquiry in the mean
    (§76.18). Such an asking has a price, nought to begin with, added to its charge where the record is
    valued; after each inquiry the price moves by ``step`` times the askings made in it less the limit, never
    below nought. With a limit each asking needs its own charge.

    Given ``told``, an asking is taken over a plainer option only where the record tells it apart by that
    many standard errors, and each asking is tried on, past ``tries``, until its count at a standing is the
    square root of the visits there (§76.23).

    A class may state ``worth``, ``untried``, ``made`` and ``begun`` anew."""

    def __init__(self, askings: Askings, charge: float | Mapping[Hashable, float], tries: int | Mapping[Hashable, int],
                 every: int = 1, sure: Sureness | None = None, limit: Mapping[Hashable, float] | None = None,
                 step: float = 0.02, told: float | None = None) -> None:
        refuse_own(self, Learning, "price")
        if any(type(count) is not int or count < 0 for count in (tries.values() if isinstance(tries, Mapping) else [tries])):
            raise ValueError("tries must be a nonnegative number of askings")
        if type(every) is not int or every < 1:
            raise ValueError("the worth is worked out again after a positive number of askings")
        if limit and not (isinstance(charge, Mapping) and limit.keys() <= charge.keys()):
            raise ValueError("a limited asking needs its own charge and a limit that is not negative")
        if not step > 0.0:
            raise ValueError("the price moves by a positive step")
        self.askings, self.charge, self.tries, self.every, self.sure = askings, charge, tries, every, sure
        self.limit, self.step, self.told, self.kernel = dict(limit or {}), float(step), told, askings.kernel
        self.uses = uses_of(askings, charge, tries, every, self.step, told)
        try:
            self.kernel.set_shares(self.uses, askings.numbers, LIMIT, self.limit)
        except self.kernel.AskerError as error:
            raise ValueError("a limited asking needs its own charge and a limit that is not negative") from error
        self.read: Reading | None = None
        self._worth = self._worked()

    @property
    def price(self) -> dict[Hashable, float]:
        """What is added to the charge of each limited asking now."""
        return {asking: self.kernel.asking_price(self.uses, self.askings.numbers, asking) for asking in self.limit}

    def _worked(self) -> Worth:
        self.read = None if self.sure is None else self.sure.reading()  # one reading for the worth and the answers
        return Worth(self.askings, self.charge, self.read, self.price, told=self.told, uses=self.uses)

    def begun(self) -> None:
        """An inquiry begins: the prices move by what the last one made of each limited asking."""
        self.kernel.begin_inquiry(self.uses)

    def made(self, asking: Hashable) -> None:
        """An asking was made and served in the inquiry in hand."""
        self.kernel.make_asking(self.uses, self.askings.numbers, asking)

    @property
    def worth(self) -> Worth:
        if self.kernel.is_due(self.uses, self.askings.book):
            self._worth = self._worked()
        return self._worth

    def untried(self, place: Hashable, chance: float, asking: Hashable) -> bool:
        """Whether ``asking`` is still to be tried at ``place`` with the best chance at ``chance``."""
        with refusing(self.kernel):
            if states(self.askings, Askings, "seen", "visits"):
                return self.kernel.is_untried_by(self.uses, self.askings.numbers, self.askings, place, chance, asking)
            return self.kernel.is_untried(self.uses, self.askings.book, self.askings.numbers, place, chance, asking)


class Unsure:
    """Asking while unsure, as a concept (§76.13).

    Asked, it gives the inquiry's answers with their chances and, beside them, the open asking worth most where
    the best answer stands, as one more hypothesis with that worth as its chance. The frame's rule then takes
    an answer or the asking, whichever has the greater chance, and an answer where they tie. Where the asking
    was taken and served, its answer is on the scratchpad under the type asked for when the concept is next
    asked: the concept hands it to the inquiry and lets go of the note.

    Given a ``Learning`` in place of a worth, the concept also keeps the record (§76.14): each asking served
    is recorded with how the inquiry stood before it and after, unless the kernel gave nothing; and an open
    asking still to be tried is offered with the chance one, so that it is made. Where the learning holds a
    ``Sureness`` and the inquiry says the chance of each of at least two answers, the chance of the answer held
    is followed over each asking, and the answers are given at the chances so read (§76.16); the record is kept
    by the chances as stated.

    Given a ``Trust`` and an inquiry that says what its sources said, the chances are the trust's (§76.17).
    Where the namer was asked and served, its answer is kept as a name for the standing it was asked at, or
    for every standing passed where the trust's coin chose this inquiry; and an inquiry the coin chose is not
    answered before the namer, while open, has been asked.

    Given a ``Promise``, what the worth promises at the inquiry's first place is kept against what each later
    place holds with the charges of the askings served taken off (§76.19); an inquiry in which an asking was
    tried, or which the coin chose, is left out.

    The kernel decides. It works out itself what the classes given here say, and asks one of their methods where a
    class states its own: of a ``Worth`` the ``offer`` and what answering is had at at every step, and for a
    ``Promise`` what is had at the first place and what each asking is charged.

    A host that learns what the answer given was paid says so with ``judged``, and one whose inquiry ended
    while an asking was being served with ``over``; a learning keeps both (§76.20, §76.21)."""

    def __init__(self, inquiry: Inquiry, worth: Worth | Learning, cost: float = 0.0, trust: Trust | None = None,
                 promise: Promise | None = None) -> None:
        self.inquiry, self.worth, self.cost, self.trust, self.promise = inquiry, worth, cost, trust, promise
        self._kernel = native.required("asking")
        self._promised = self._kernel.open_promise() if promise is None else promise.book
        self._stood: tuple[Hashable] | None = None  # the place where the inquiry last stood
        self._asked: tuple[Hashable, Request, Hashable] | None = None  # the asking, its request and the place it was made at
        # Whether a class states itself how it is recorded, tried, heard or weighed, and the worth that the last was read of.
        learns = stated(worth, Learning) if isinstance(worth, Learning) else frozenset[str]()
        kept = stated(worth.askings, Askings) if isinstance(worth, Learning) else frozenset[str]()
        self._records_by = "made" in learns or "note" in kept or "judged" in kept
        self._tries_by = ("untried" in learns or "seen" in kept or "visits" in kept
                          or promise is not None and states(promise, Promise, "begun", "holds", "void"))
        self._hears_by = trust is not None and states(trust, Trust, "note", "chances", "fit")
        self._weighed: Worth | None = None
        self._weighs_by = False
        self._passed: list[Mapping[Hashable, Sequence[float]]] = []  # what the sources said, for a trust that states its own word
        self._state = self._kernel.open_inquiry(trust is not None and trust.tossed(), isinstance(worth, Learning))
        if isinstance(worth, Learning):
            worth.begun()

    def judged(self, paid: float) -> None:
        """The answer given where the inquiry last stood was paid the share ``paid``."""
        if isinstance(self.worth, Learning) and self._stood is not None:
            askings = self.worth.askings
            if self._records_by:
                return askings.judged(*self._stood, self._kernel.best_chance(self._state), paid)
            with refusing(self._kernel):
                self._kernel.judge_inquiry(self._state, askings.book, askings.numbers, *self._stood, paid)

    def over(self, paid: float = 0.0) -> None:
        """The inquiry ended while an asking was being served, with the share ``paid`` had."""
        if isinstance(self.worth, Learning) and self._asked is not None:
            askings, (asking, _, place) = self.worth.askings, self._asked
            with refusing(self._kernel):
                if self._records_by:
                    self._kernel.end_by(self._state, self.worth, place, asking, OVER, paid)
                else:
                    self._kernel.end_inquiry(self._state, self.worth.uses, askings.book, askings.numbers, place, asking, OVER, paid)
        self._asked = None

    def _served(self, memory: WorkingMemory) -> tuple[Hashable, Hashable] | None:
        """The place and the asking whose answer the memory now has, once the inquiry has taken it."""
        asked, self._asked = self._asked, None
        if asked is None or asked[1].type_id not in memory.scratch:
            return None
        asking, request, place = asked
        answer = memory.scratch.read(request.type_id)
        self.inquiry.take(asking, answer)
        memory.scratch.drop(request.type_id)
        return None if answer is None else (place, asking)

    def _decides_by(self, worth: Worth, learning: Learning | None) -> bool:
        """Whether something decided by is said by a method that a class states itself."""
        if worth is not self._weighed:
            self._weighed, self._weighs_by = worth, not stated(worth, Worth).isdisjoint(_WEIGHED_BY)
        return self._weighs_by or self._tries_by or learning is not None and worth.uses is not learning.uses

    def _heard(self, said: Mapping[Hashable, Sequence[float]], trust: Trust, by_namer: bool) -> list[float]:
        """The chances of the answers from what the sources say."""
        if not self._hears_by:
            return self._kernel.hear_sources(self._state, trust.book, trust.numbers, tuple(said), tuple(said.values()), by_namer)
        named = (said[trust.namer],) if by_namer and trust.namer in said else ()
        chances = self._kernel.hear_by(self._state, trust, self._passed, said, named)
        self._passed.append(said)
        return chances

    def _follow(self, sure: Sureness, chances: array[float]) -> None:
        """Keeps how the chance of the answer held changed over the asking served."""
        if not states(sure, Sureness, "note"):
            self._kernel.follow(self._state, sure.book, chances)
        elif change := self._kernel.held_change(self._state, chances):
            sure.note(*change)

    def think(self, memory: WorkingMemory) -> Opinion:
        served, learning = self._served(memory), self.worth if isinstance(self.worth, Learning) else None
        standing, trust, kernel = self.inquiry.standing(), self.trust, self._kernel
        with refusing(kernel):
            if trust is None or standing.said is None:
                chances = array("d", standing.chances)
            else:
                chances = array("d", self._heard(standing.said, trust, served is not None and served[1] == trust.namer))
            hypotheses = list(range(len(chances)) if standing.hypotheses is None else standing.hypotheses)
            if not chances or len(hypotheses) != len(chances):
                raise ValueError("a standing needs one chance for each of at least one answer")
            if learning is not None and served is not None:
                if self._records_by:
                    kernel.arrive_by(self._state, learning, *served, standing.place, chances)
                else:
                    kernel.arrive(self._state, learning.uses, learning.askings.book, learning.askings.numbers, *served, standing.place, chances)
                if learning.sure is not None:
                    self._follow(learning.sure, chances)
            worth = self.worth if learning is None else learning.worth
            open_here, shown, before = tuple(standing.open), array("d", chances), () if served is None else served[1:]
            readings = chances if worth.read is None else np.ascontiguousarray(worth.read(np.array(chances)), dtype=np.float64)
            namer = open_here.index(trust.namer) if trust is not None and trust.namer in standing.open else -1
            taken: dict[str, Any]
            if self._decides_by(worth, learning):
                taken = kernel.decide_by(self._state, worth, learning, self.promise, standing.place, standing.open, open_here,
                                         before, namer, chances, readings, shown)
            else:
                taken = kernel.decide(self._state, worth.uses, worth.worths, worth.askings.book, self._promised, worth.askings.numbers,
                                      standing.place, open_here, before, namer, chances, readings, shown)
        self._stood = (standing.place,)
        if taken["choice"] < 0:
            return Opinion(shown.tolist(), hypotheses)
        asking = open_here[taken["choice"]]
        self._asked = (asking, standing.open[asking], standing.place)
        return Opinion([*shown, taken["worth"]], [*hypotheses, standing.open[asking]])
