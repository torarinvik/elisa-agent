"""Hypotheses kept and wondered about as it was in Python, to compare the native way with."""

from __future__ import annotations

import json
from collections import Counter
from collections.abc import Callable, Hashable, Iterable, Mapping

from nca.abi import Request
from nca.evidence.experiments import expected_test_gain, splitting
from nca.exploring.hypotheses import _END, Changed, Maker, Rule, Standing
from nca.exploring.worth import Offer, Weighing
from nca.memory.channels import Store
from nca.memory.working import WorkingMemory
from nca.objects import canonical
from nca.thinking import Opinion
from nca.value_codec import decode_value, encode_value


class Hypotheses:
    """What was shown and what was proposed, in the channel ``channel`` of ``store``."""

    def __init__(self, store: Store, channel: str = "hypotheses") -> None:
        self._store, self._channel = store, channel
        self.shown: dict[Hashable, Hashable] = {}
        self.proposed: dict[str, dict[Hashable, Hashable]] = {}
        self._next = 0
        for address, encoded in store.read(channel, 0, _END):
            entry = json.loads(encoded)
            if entry["kind"] == "shown":
                self.shown[decode_value(entry["test"])] = decode_value(entry["outcome"])
            else:
                self.proposed[entry["name"]] = {decode_value(test): decode_value(outcome)
                                                for test, outcome in entry["rule"]}
            self._next = address + 1

    def _keep(self, entry: dict[str, object]) -> None:
        self._store.write([(self._channel, self._next, canonical(entry), None)], self._store.clock())
        self._next += 1

    def show(self, test: Hashable, outcome: Hashable) -> None:
        """Keep what a test showed. ``Changed`` where it showed another outcome before; that one is kept."""
        if test in self.shown:
            if self.shown[test] != outcome:
                raise Changed(f"test {test!r} showed {self.shown[test]!r} before and {outcome!r} now")
            return
        self._keep({"kind": "shown", "test": encode_value(test), "outcome": encode_value(outcome)})
        self.shown[test] = outcome

    def propose(self, name: str, rule: Rule) -> bool:
        """Keep a hypothesis under a name; false where the name already has that rule."""
        rule = dict(rule)
        if name in self.proposed:
            if self.proposed[name] != rule:
                raise ValueError(f"the name {name!r} is another hypothesis already")
            return False
        self._keep({"kind": "proposed", "name": name,
                    "rule": [[encode_value(test), encode_value(outcome)] for test, outcome in rule.items()]})
        self.proposed[name] = rule
        return True

    def wonder(self, maker: Maker) -> list[str]:
        """Propose what a maker makes from what was shown, leaving out names already proposed and rules that
        what was shown refutes. The names newly proposed."""
        new = []
        for name, rule in maker(dict(self.shown)):
            if name not in self.proposed and _refuting(rule, self.shown) is None:
                self.propose(name, rule)
                new.append(name)
        return new

    def refuting(self, name: str) -> Hashable | None:
        """A test shown whose outcome the hypothesis denies, or nothing where it is open."""
        return _refuting(self.proposed[name], self.shown)

    def standing(self, name: str) -> Standing:
        """Open, or refuted by a test shown."""
        return Standing.OPEN if self.refuting(name) is None else Standing.REFUTED

    def open(self) -> dict[str, dict[Hashable, Hashable]]:
        """The hypotheses no test shown refutes."""
        return {name: rule for name, rule in self.proposed.items() if _refuting(rule, self.shown) is None}

    def next_test(self, tests: Iterable[Hashable]) -> Hashable | None:
        """Of the tests not yet shown that every open hypothesis speaks of, the one that splits the open
        hypotheses best (§65.3); nothing where none tells two of them apart."""
        rules = list(self.open().values())
        return splitting(rules, [test for test in tests
                                 if test not in self.shown and all(test in rule for rule in rules)])


def _refuting(rule: Rule, shown: Mapping[Hashable, Hashable]) -> Hashable | None:
    return next((test for test, outcome in shown.items() if test in rule and rule[test] != outcome), None)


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
        self._refused: set[Hashable] = set()

    def think(self, memory: WorkingMemory) -> Opinion:
        """The outcomes of the test in question with their chances, and an asking where a test is worth more."""
        if self._asked is not None and self._asked[1].type_id in memory.scratch:
            test, request = self._asked
            outcome = memory.scratch.read(request.type_id)
            memory.scratch.drop(request.type_id)
            if outcome is None or not isinstance(outcome, Hashable):
                self._refused.add(test)
            else:
                try:
                    self.hypotheses.show(test, outcome)
                except Changed:
                    self.changed.append(test)
                    self._refused.add(test)
        self._asked = None
        wanted = self.question(memory)
        if wanted is None:
            return Opinion()
        if wanted in self.hypotheses.shown:
            return Opinion([1.0], [self.hypotheses.shown[wanted]])
        if self.maker is not None and not self.hypotheses.open():
            self.hypotheses.wonder(self.maker)
        rules = [rule for rule in self.hypotheses.open().values() if wanted in rule]
        if not rules:
            return Opinion()
        foretold = Counter(rule[wanted] for rule in rules)
        outcomes = list(foretold)
        chances = [foretold[outcome] / len(rules) for outcome in outcomes]
        test = self._worth_making(memory, rules, wanted, max(chances))
        if test is None:
            return Opinion(chances, outcomes)
        self._asked = (test, self.asking(test))
        return Opinion([*chances, 1.0], [*outcomes, self._asked[1]])

    def _worth_making(self, memory: WorkingMemory, rules: list[dict[Hashable, Hashable]], wanted: Hashable,
                      now: float) -> Hashable | None:
        """The test worth most where it is worth more than answering now."""
        prior = [1.0 / len(rules)] * len(rules)
        answers = sorted(set(rule[wanted] for rule in rules), key=repr)

        def answered(belief: tuple[float, ...]) -> float:
            return max(sum(share for share, rule in zip(belief, rules, strict=True) if rule[wanted] == answer)
                       for answer in answers)

        offers = [Offer(_ANSWER, usefulness=now)]
        for test in self.tests(memory):
            if test in self.hypotheses.shown or test in self._refused or not all(test in rule for rule in rules):
                continue
            shown = sorted({rule[test] for rule in rules}, key=repr)
            if len(shown) < 2:
                continue
            gain = expected_test_gain(prior, [[float(rule[test] == outcome) for outcome in shown] for rule in rules],
                                      answered, 1, 0.0)
            chance, harm = (0.0, 0.0) if self.risk is None else self.risk(test)
            price = self.price(test) if callable(self.price) else self.price
            offers.append(Offer(test, usefulness=now, knowledge=max(gain, 0.0), cost=price, risk=chance, harm=harm))
        chosen = self.weighing.choose(offers)
        return None if chosen is None or chosen.name is _ANSWER else chosen.name


class _Answer:
    def __repr__(self) -> str:
        return "ANSWER"


_ANSWER = _Answer()
