"""Hypotheses in the thinking frame: a concept that answers what a test would show, or has another made (§87.6).

``Wondering`` holds the hypotheses of §87.4. Asked, it reads the test in question off the memory and gives each
outcome the share of the open hypotheses that foretell it. Each other test still open is weighed against
answering now as an offer of §87.1; where one is worth more, the concept offers an asking of the kernel for it,
and keeps what the kernel answers as shown. What a test is, how the question is read and how a test is asked
for are the host's.
"""
from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable
from functools import partial

from nca import native
from nca.abi import Request
from nca.exploring.hypotheses import _UNPAIRED, Hypotheses, Maker
from nca.exploring.worth import UNSOUND, Weighing, _named
from nca.held import Held
from nca.memory.working import WorkingMemory
from nca.thinking import Opinion


class Wondering(Held, decided=("weighing",)):
    """A concept over kept hypotheses.

    ``question`` reads the test whose outcome is wanted, or ``None`` where there is none; ``tests`` gives the
    tests that could be made now; ``asking`` makes the request that has the kernel make one, answered by its
    outcome. ``price`` is what a test costs as a share of what a right answer is worth, one number or one for
    each test. ``weighing`` holds the limit on risk and the opportunities knowledge is counted over, or says itself what
    a test is worth, given as an offer with the name of the test and the usefulness of answering now, and
    ``risk`` gives a test's chance of harm and the harm. Given a ``maker``, new hypotheses are proposed from
    what was shown whenever none is open. ``changed`` holds the tests that showed another outcome than was kept.
    """

    def __init__(self, hypotheses: Hypotheses, question: Callable[[WorkingMemory], Hashable | None],
                 tests: Callable[[WorkingMemory], Iterable[Hashable]], asking: Callable[[Hashable], Request], *,
                 price: float | Callable[[Hashable], float] = 0.0, weighing: Weighing = Weighing(),
                 risk: Callable[[Hashable], tuple[float, float]] | None = None, maker: Maker | None = None,
                 cost: float = 0.0) -> None:
        self.hypotheses, self.question, self.tests, self.asking = hypotheses, question, tests, asking
        self.price, self.risk, self.maker, self.cost = price, risk, maker, cost
        self._kernel = native.required("hypotheses")
        self._weighing = weighing
        self._state = self._kernel.open_wondering(weighing.opportunities, weighing.risk_limit)
        self._request: Request | None = None

    @property
    def changed(self) -> list[Hashable]:
        """The tests that showed another outcome than was kept for them. A copy: adding to it changes nothing here."""
        return list(map(self.hypotheses._tests.__getitem__, self._kernel.changed_tests(self._state)))

    def _came(self, memory: WorkingMemory) -> tuple[Hashable, ...] | None:
        """What the memory has of the test asked for: nothing at all, an answer without an outcome, or the outcome."""
        assert self._request is not None
        if self._request.type_id not in memory.scratch:
            return None
        outcome = memory.scratch.read(self._request.type_id)
        memory.scratch.drop(self._request.type_id)
        return () if outcome is None or not isinstance(outcome, Hashable) else (outcome,)

    def think(self, memory: WorkingMemory) -> Opinion:
        """The outcomes of the test in question with their chances, and an asking where a test is worth more."""
        hypotheses: list[object] = []
        tests: list[Hashable] = []
        # In the order in which the kernel reads it (`WonderingHeld`).
        host = (self.hypotheses._caller, memory, self.question, self.tests, (tests, self.price, self.risk, _UNPAIRED), self.maker,
                partial(self._came, memory), [], self._weighing.asked(partial(_named, tests)))
        try:
            chances = self._kernel.wonder_on(self.hypotheses._book, self._state, host, hypotheses)
        except self._kernel.ThinkingError as error:
            raise ValueError("; ".join(UNSOUND.values())) from error
        if not hypotheses:
            return Opinion()
        if self._kernel.is_asking(self._state):
            self._request = self.asking(hypotheses.pop())  # type: ignore[arg-type]
            hypotheses.append(self._request)
        return Opinion(list(chances), hypotheses)
