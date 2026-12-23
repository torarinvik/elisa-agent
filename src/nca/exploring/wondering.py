"""Hypotheses in the thinking frame: a concept that answers what a test would show, or has another made (§87.6).

``Wondering`` holds the hypotheses of §87.4. Asked, it reads the test in question off the memory and gives each
outcome the share of the open hypotheses that foretell it. Each other test still open is weighed against
answering now as an offer of §87.1; where one is worth more, the concept offers an asking of the kernel for it,
and keeps what the kernel answers as shown. What a test is, how the question is read and how a test is asked
for are the host's.
"""
from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable

from nca.abi import Request
from nca.exploring.hypotheses import Changed, Hypotheses, Maker
from nca.exploring.worth import Offer, Weighing
from nca.memory.working import WorkingMemory
from nca.thinking import Opinion


class Wondering:
    """A concept over kept hypotheses.

    ``question`` reads the test whose outcome is wanted, or ``None`` where there is none; ``tests`` gives the
    tests that could be made now; ``asking`` makes the request that has the kernel make one, answered by its
    outcome. ``price`` is what a test costs as a share of what a right answer is worth, one number or one for
    each test. ``weighing`` holds the limit on risk and the opportunities knowledge is counted over, and
    ``risk`` gives a test's chance of harm and the harm. Given a ``maker``, new hypotheses are proposed from
    what was shown whenever none is open. ``changed`` holds the tests that showed another outcome than was kept.
    """

    def __init__(self, hypotheses: Hypotheses, question: Callable[[WorkingMemory], Hashable | None],
                 tests: Callable[[WorkingMemory], Iterable[Hashable]], asking: Callable[[Hashable], Request], *,
                 price: float | Callable[[Hashable], float] = 0.0, weighing: Weighing = Weighing(),
                 risk: Callable[[Hashable], tuple[float, float]] | None = None, maker: Maker | None = None,
                 cost: float = 0.0) -> None:
        self.hypotheses, self.question, self.tests, self.asking = hypotheses, question, tests, asking
        self.price, self.weighing, self.risk, self.maker, self.cost = price, weighing, risk, maker, cost
        self.changed: list[Hashable] = []
        self._asked: tuple[Hashable, Request] | None = None

    def think(self, memory: WorkingMemory) -> Opinion:
        """The outcomes of the test in question with their chances, and an asking where a test is worth more."""
        if self._asked is not None and self._asked[1].type_id in memory.scratch:
            test, request = self._asked
            outcome = memory.scratch.read(request.type_id)
            memory.scratch.drop(request.type_id)
            if outcome is None or not isinstance(outcome, Hashable):
                self.hypotheses.refuse(test)
            else:
                try:
                    self.hypotheses.show(test, outcome)
                except Changed:
                    self.changed.append(test)
                    self.hypotheses.refuse(test)
        self._asked = None
        wanted = self.question(memory)
        if wanted is None:
            return Opinion()
        if self.hypotheses.showed(wanted):
            return Opinion([1.0], [self.hypotheses.shown[wanted]])
        if self.maker is not None and not self.hypotheses.open():
            self.hypotheses.wonder(self.maker)
        foretold = self.hypotheses.foretold(wanted)
        if not foretold:
            return Opinion()
        test = self._worth_making(memory, wanted, max(foretold.values()))
        if test is None:
            return Opinion(list(foretold.values()), list(foretold))
        self._asked = (test, self.asking(test))
        return Opinion([*foretold.values(), 1.0], [*foretold, self._asked[1]])

    def _worth_making(self, memory: WorkingMemory, wanted: Hashable, now: float) -> Hashable | None:
        """The test worth most where it is worth more than answering now."""
        tests = list(self.tests(memory))
        chosen = self.weighing.choose([Offer(_ANSWER, usefulness=now), *(
            self._offer(test, now, gain) for test, gain in zip(tests, self.hypotheses.gains(wanted, tests), strict=True) if gain >= 0.0)])
        return None if chosen is None or chosen.name is _ANSWER else chosen.name

    def _offer(self, test: Hashable, now: float, gain: float) -> Offer:
        """A test as an offer, with what the host says of its price and its risk."""
        chance, harm = (0.0, 0.0) if self.risk is None else self.risk(test)
        return Offer(test, usefulness=now, knowledge=gain, cost=self.price(test) if callable(self.price) else self.price,
                     risk=chance, harm=harm)


class _Answer:
    def __repr__(self) -> str:
        return "ANSWER"


_ANSWER = _Answer()
