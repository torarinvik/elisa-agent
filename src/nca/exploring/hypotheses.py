"""Hypotheses of the agent's own, kept (§87.4).

A hypothesis is a rule in the sense of §65: it gives tests their outcomes. ``Hypotheses`` keeps what was shown
and what was proposed as two kinds of entry in one channel of a store, and reads how each hypothesis stands off
the two, so a guess is never kept as evidence. Opened again on the same store it knows every test shown and
every hypothesis proposed, and a refuted one stays refuted (87.5). Tests, outcomes and the rules proposed are
the host's; here they are scalars or tuples of them.
"""
from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Mapping
from enum import Enum
from functools import partial

from nca import native
from nca.exploring.worth import UNSOUND, Weighing, _named
from nca.held import Held, Reported
from nca.memory.channels import Store
from nca.value_codec import KINDS, REFUSED

Rule = Mapping[Hashable, Hashable]
Maker = Callable[[Mapping[Hashable, Hashable]], Iterable[tuple[str, Rule]]]
"""Given what was shown, hypotheses to propose, each under a name."""
_END = 2**62
_REFUSED = ((ValueError, "a hypothesis is made as a name and a rule"),)
_UNREADABLE = "", "it is that of no hypothesis", "its values lie in one another more than 256 levels deep, and each tuple takes two"
_UNPAIRED = ValueError, "the risk of a test is a chance and a harm"


class Changed(ValueError):
    """A test showed another outcome than the one kept for it: the thing tested is not what it was."""


class Standing(Enum):
    """How a hypothesis stands by what was shown."""

    OPEN = "open"
    REFUTED = "refuted"


def _keep(store: Store, channel: str, address: int, entry: bytes) -> None:
    store.write([(channel, address, entry, None)], store.clock())


class Hypotheses(Held, decided=("open", "propose", "refuting", "show", "wonder")):
    """What was shown and what was proposed, in the channel ``channel`` of ``store``.

    Tests and outcomes that Python calls equal, such as ``1``, ``1.0`` and ``True``, are one here, since rules are
    dictionaries; the first met is given back. A store with an entry that cannot be read is not opened, and is left as it is."""

    def __init__(self, store: Store, channel: str = "hypotheses") -> None:
        self._kernel = native.required("hypotheses")
        self._book = self._kernel.open_book()
        self._names: dict[Hashable, int] = {}
        self._tests: list[Hashable] = []
        # In the order in which the kernel reads it (`KeepingHeld`).
        self._caller = ({}, self._tests, {}, [], self._names, [], KINDS, (*REFUSED.values(), *_REFUSED), partial(_keep, store, channel), None)
        if fault := self._kernel.read_entries(self._book, self._caller, store.read(channel, 0, _END)):
            address, reason = fault
            raise ValueError(f"entry {address} of the channel {channel!r} cannot be read: {_UNREADABLE[reason]}")

    @property
    def shown(self) -> Mapping[Hashable, Hashable]:
        """The outcome of each test shown, to read. ``show`` adds to them."""
        return Reported(self._kernel.shown(self._book, self._caller))

    @property
    def proposed(self) -> Mapping[str, dict[Hashable, Hashable]]:
        """Each hypothesis by its name, to read. ``propose`` adds to them."""
        return Reported(self._rules(False))

    def _rules(self, only_open: bool) -> dict[str, dict[Hashable, Hashable]]:
        rules: dict[str, dict[Hashable, Hashable]] = {}
        self._kernel.give_rules(self._book, self._caller, only_open, rules)
        return rules

    def showed(self, test: Hashable) -> bool:
        """Whether a test was shown."""
        return self._kernel.was_shown(self._book, self._caller, test)

    def show(self, test: Hashable, outcome: Hashable) -> None:
        """Keep what a test showed. ``Changed`` where it showed another outcome before; that one is kept."""
        if self._kernel.show(self._book, self._caller, test, outcome) < 0:
            raise Changed(f"test {test!r} showed {self.shown[test]!r} before and {outcome!r} now")

    def propose(self, name: str, rule: Rule) -> bool:
        """Keep a hypothesis under a name; false where the name already has that rule. The entry has the tests of the rule in
        their order there."""
        kept = self._kernel.propose(self._book, self._caller, name, dict(rule))
        if kept < 0:
            raise ValueError(f"the name {name!r} is another hypothesis already")
        return kept > 0

    def wonder(self, maker: Maker) -> list[str]:
        """Propose what a maker makes from what was shown, leaving out names already proposed and rules that
        what was shown refutes. The names newly proposed."""
        names: list[str] = []
        self._kernel.wonder(self._book, self._caller, maker(dict(self.shown)), names)
        return names

    def refuting(self, name: str) -> Hashable | None:
        """A test shown whose outcome the hypothesis denies, or nothing where it is open."""
        test = self._kernel.refuting(self._book, self._names[name])
        return None if test < 0 else self._tests[test]

    def standing(self, name: str) -> Standing:
        """Open, or refuted by a test shown."""
        return Standing.OPEN if self._kernel.refuting(self._book, self._names[name]) < 0 else Standing.REFUTED

    def open(self) -> dict[str, dict[Hashable, Hashable]]:
        """The hypotheses no test shown refutes."""
        return self._rules(True)

    def next_test(self, tests: Iterable[Hashable]) -> Hashable | None:
        """Of the tests not yet shown that every open hypothesis speaks of, the one that splits the open
        hypotheses best (§65.3); nothing where none tells two of them apart."""
        tests = list(tests)
        place = self._kernel.next_test(self._book, self._caller, tests)
        return None if place < 0 else tests[place]

    def foretold(self, test: Hashable) -> dict[Hashable, float]:
        """The outcomes that open hypotheses foretell for a test, each with the share of these that foretell it."""
        shares: dict[Hashable, float] = {}
        self._kernel.give_foretold(self._book, self._caller, test, shares)
        return shares

    def gains(self, wanted: Hashable, tests: Iterable[Hashable]) -> list[float]:
        """By how much each test raises the chance of the right outcome for ``wanted``; below 0 for one that was
        shown or refused, that tells no two open hypotheses apart or that not all of them speak of."""
        return self._kernel.gains(self._book, self._caller, wanted, list(tests))

    def worth_making(self, wanted: Hashable, tests: Iterable[Hashable], now: float, weighing: Weighing, *,
                     price: float | Callable[[Hashable], float] = 0.0,
                     risk: Callable[[Hashable], tuple[float, float]] | None = None) -> tuple[Hashable] | None:
        """The test worth most to make before ``wanted`` is answered, alone in a tuple, where one is worth more than answering now,
        which is right with the chance ``now``. ``price`` is what a test costs, and ``risk`` gives its chance of harm and the harm."""
        tests = list(tests)
        try:
            # In the order in which the kernel reads it (`TestingHeld`).
            place = self._kernel.choose_test(self._book, self._caller, wanted, (tests, price, risk, _UNPAIRED), now, weighing.opportunities,
                                             weighing.risk_limit, weighing.asked(partial(_named, tests)))
        except self._kernel.TestingError as error:
            raise ValueError(UNSOUND[error.variant]) from None
        return None if place < 0 else (tests[place],)

    def refuse(self, test: Hashable) -> None:
        """Leave a test out of those worth making, for as long as these hypotheses are open."""
        self._kernel.refuse_test(self._book, self._caller, test)
