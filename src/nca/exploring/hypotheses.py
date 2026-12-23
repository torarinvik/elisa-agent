"""Hypotheses of the agent's own, kept (§87.4).

A hypothesis is a rule in the sense of §65: it gives tests their outcomes. ``Hypotheses`` keeps what was shown
and what was proposed as two kinds of entry in one channel of a store, and reads how each hypothesis stands off
the two, so a guess is never kept as evidence. Opened again on the same store it knows every test shown and
every hypothesis proposed, and a refuted one stays refuted (87.5). Tests, outcomes and the rules proposed are
the host's; here they are scalars or tuples of them.
"""
from __future__ import annotations

import json
from array import array
from collections.abc import Callable, Hashable, Iterable, Iterator, Mapping, Sequence
from enum import Enum
from itertools import count
from types import MappingProxyType, ModuleType
from typing import cast

from nca import native
from nca.memory.channels import Store
from nca.value_codec import decode_value

Rule = Mapping[Hashable, Hashable]
Maker = Callable[[Mapping[Hashable, Hashable]], Iterable[tuple[str, Rule]]]
"""Given what was shown, hypotheses to propose, each under a name."""
_END = 2**62
_REFUSED: Mapping[str, tuple[type[Exception], str]] = {
    "Unsupported": (TypeError, "model values must be JSON scalars or tuples"),
    "Infinite": (ValueError, "canonical encoding needs finite numbers"),
    "Deep": (RecursionError, "tuples lie in one another too deeply")}
"""What is raised for each reason of the kernel's not to write a value."""
_KINDS = str, int, float, bool, type(None), tuple
"""The types of the values that are kept, in the order in which the kernel knows them."""


class Changed(ValueError):
    """A test showed another outcome than the one kept for it: the thing tested is not what it was."""


class Standing(Enum):
    """How a hypothesis stands by what was shown."""

    OPEN = "open"
    REFUTED = "refuted"


class _Numbered:
    """The caller's values behind the numbers of the kernel, equal ones alike."""

    def __init__(self, kernel: ModuleType) -> None:
        self._kernel = kernel
        self._numbers: dict[Hashable, int] = {}
        self._values: list[Hashable] = []

    def numbers(self, values: Iterable[Hashable], adding: bool = True) -> array[int]:
        """The number of each value. One not met before gets the next, or -1 without ``adding``."""
        return array("q", self._kernel.number_values(list(values), self._numbers, self._values, adding))

    def values(self, numbers: Iterable[int]) -> Iterator[Hashable]:
        """The value of each number."""
        return map(self._values.__getitem__, numbers)


class Hypotheses:
    """What was shown and what was proposed, in the channel ``channel`` of ``store``."""

    def __init__(self, store: Store, channel: str = "hypotheses") -> None:
        self._kernel = native.required("hypotheses")
        self._store, self._channel = store, channel
        self._book = self._kernel.open_book()
        self._tests, self._outcomes, self._names = _Numbered(self._kernel), _Numbered(self._kernel), _Numbered(self._kernel)
        self._next = 0
        for address, encoded in store.read(channel, 0, _END):
            entry = json.loads(encoded)
            if entry["kind"] == "shown":
                self._show(decode_value(entry["test"]), decode_value(entry["outcome"]))
            else:
                self._propose(entry["name"], {decode_value(test): decode_value(outcome) for test, outcome in entry["rule"]})
            self._next = address + 1

    def _keep(self, write: Callable[..., bytes], *parts: object) -> None:
        try:
            entry = write(*parts, _KINDS)
        except self._kernel.ValueTextError as error:
            kind, reason = _REFUSED[error.variant]
            raise kind(reason) from None
        self._store.write([(self._channel, self._next, entry, None)], self._store.clock())
        self._next += 1

    def _show(self, test: Hashable, outcome: Hashable) -> None:
        self._kernel.show(self._book, *self._tests.numbers([test]), *self._outcomes.numbers([outcome]))

    def _propose(self, name: str, rule: Rule) -> None:
        self._kernel.propose(self._book, self._tests.numbers(rule), self._outcomes.numbers(rule.values()))
        self._names.numbers([name])

    def _rule(self, number: int) -> dict[Hashable, Hashable]:
        return self._paired(self._kernel.rule_of(self._book, number))

    def _paired(self, numbers: Sequence[int]) -> dict[Hashable, Hashable]:
        """Tests with their outcomes, from the numbers of all tests and then of all outcomes."""
        count = len(numbers) // 2
        return dict(zip(self._tests.values(numbers[:count]), self._outcomes.values(numbers[count:]), strict=True))

    def _number(self, name: str) -> int:
        number, = self._names.numbers([name], adding=False)
        if number < 0:
            raise KeyError(name)
        return number

    @property
    def shown(self) -> Mapping[Hashable, Hashable]:
        """The outcome of each test shown, to read. ``show`` adds to them."""
        return MappingProxyType(self._paired(self._kernel.shown(self._book)))

    @property
    def proposed(self) -> Mapping[str, dict[Hashable, Hashable]]:
        """Each hypothesis by its name, to read. ``propose`` adds to them."""
        names = cast(Iterable[str], self._names.values(range(self._kernel.count_rules(self._book))))
        return MappingProxyType(dict(zip(names, map(self._rule, count()))))

    def showed(self, test: Hashable) -> bool:
        """Whether a test was shown."""
        return bool(self._kernel.shown_outcome(self._book, *self._tests.numbers([test], adding=False)) >= 0)

    def show(self, test: Hashable, outcome: Hashable) -> None:
        """Keep what a test showed. ``Changed`` where it showed another outcome before; that one is kept."""
        if self.showed(test):
            before = self.shown[test]
            if before != outcome:
                raise Changed(f"test {test!r} showed {before!r} before and {outcome!r} now")
            return
        self._keep(self._kernel.shown_entry, test, outcome)
        self._show(test, outcome)

    def propose(self, name: str, rule: Rule) -> bool:
        """Keep a hypothesis under a name; false where the name already has that rule."""
        rule = dict(rule)
        known, = self._names.numbers([name], adding=False)
        if known >= 0:
            if not self._kernel.same(self._book, known, self._tests.numbers(rule), self._outcomes.numbers(rule.values())):
                raise ValueError(f"the name {name!r} is another hypothesis already")
            return False
        self._keep(self._kernel.proposed_entry, name, list(rule), list(rule.values()))
        self._propose(name, rule)
        return True

    def wonder(self, maker: Maker) -> list[str]:
        """Propose what a maker makes from what was shown, leaving out names already proposed and rules that
        what was shown refutes. The names newly proposed."""
        return [name for name, rule in maker(dict(self.shown)) if self._fits(rule) and self._new(name) and self.propose(name, rule)]

    def _new(self, name: str) -> bool:
        return self._names.numbers([name], adding=False)[0] < 0

    def _fits(self, rule: Rule) -> bool:
        """Whether nothing shown refutes a rule that is not kept."""
        return not self._kernel.denied(self._book, self._tests.numbers(rule, adding=False),
                                       self._outcomes.numbers(rule.values(), adding=False))

    def refuting(self, name: str) -> Hashable | None:
        """A test shown whose outcome the hypothesis denies, or nothing where it is open."""
        test = self._kernel.refuting(self._book, self._number(name))
        return None if test < 0 else next(self._tests.values([test]))

    def standing(self, name: str) -> Standing:
        """Open, or refuted by a test shown."""
        return Standing.OPEN if self._kernel.refuting(self._book, self._number(name)) < 0 else Standing.REFUTED

    def open(self) -> dict[str, dict[Hashable, Hashable]]:
        """The hypotheses no test shown refutes."""
        numbers = self._kernel.open_rules(self._book)
        return dict(zip(cast(Iterable[str], self._names.values(numbers)), map(self._rule, numbers), strict=True))

    def next_test(self, tests: Iterable[Hashable]) -> Hashable | None:
        """Of the tests not yet shown that every open hypothesis speaks of, the one that splits the open
        hypotheses best (§65.3); nothing where none tells two of them apart."""
        tests = list(tests)
        place = self._kernel.next_test(self._book, self._tests.numbers(tests, adding=False))
        return None if place < 0 else tests[place]

    def foretold(self, test: Hashable) -> dict[Hashable, float]:
        """The outcomes that open hypotheses foretell for a test, each with the share of these that foretell it."""
        told = self._kernel.foretell(self._book, *self._tests.numbers([test], adding=False))
        return dict(zip(self._outcomes.values(told[::2]), self._kernel.shares(array("q", told)), strict=True))

    def gains(self, wanted: Hashable, tests: Iterable[Hashable]) -> list[float]:
        """By how much each test raises the chance of the right outcome for ``wanted``; below 0 for one that was
        shown or refused, that tells no two open hypotheses apart or that not all of them speak of."""
        number, = self._tests.numbers([wanted], adding=False)
        return list(self._kernel.gains(self._book, number, self._tests.numbers(tests, adding=False)))

    def refuse(self, test: Hashable) -> None:
        """Leave a test out of those worth making, for as long as these hypotheses are open."""
        self._kernel.refuse(self._book, *self._tests.numbers([test]))
