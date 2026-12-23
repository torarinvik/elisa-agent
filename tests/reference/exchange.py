"""Learning by parts and exchanging parts as they were in Python, to compare the native learning with."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from operator import eq
from typing import Generic, TypeVar

from nca.learning.exchange import Amended, Cases, Part, Rule

X = TypeVar("X")
Y = TypeVar("Y")


def failed(part: Part[X], held: Cases, most: int | None = None) -> list[tuple[X, Hashable]]:
    """``nca.learning.exchange.Part.failed`` in Python."""
    wrong: list[tuple[X, Hashable]] = []
    for met, answer in held:
        if not part.right(part.says(met), answer):
            wrong.append((met, answer))
            if most is not None and len(wrong) >= most:
                break
    return wrong


class Kept(Generic[X]):
    """``nca.learning.exchange.Kept`` in Python."""

    def __init__(self, bound: Callable[[Rule, Hashable], Rule], same: Callable[[Rule], Hashable],
                 asked: Callable[[Rule], int]) -> None:
        self._bound, self._same, self._asked = bound, same, asked
        self.rules: dict[Hashable, Rule] = {}
        self.times: dict[Hashable, int] = {}

    def keep(self, rule: Rule) -> None:
        """Keep a rule, or count once more a rule already kept."""
        name = self._same(rule)
        self.rules.setdefault(name, rule)
        self.times[name] = self.times.get(name, 0) + 1

    def tried(self, place: Hashable, cases: Cases, right: Callable[[Hashable, Hashable], bool] = eq) -> Rule | None:
        """The first kept rule that, as the rule of this place, is right on every case; ``None`` if none is."""
        for name in sorted(self.rules, key=lambda name: (-self.times[name], -self._asked(self.rules[name]))):
            rule = self._bound(self.rules[name], place)
            if all(right(rule(met), answer) for met, answer in cases):
                return rule
        return None


class ByParts(Generic[X, Y]):
    """``nca.learning.exchange.ByParts`` in Python."""

    def __init__(self, fit: Callable[[Hashable, Cases], Rule], asked: Callable[[Rule], int],
                 apart: Callable[[X, Y], Mapping[Hashable, Hashable] | None],
                 together: Callable[[X, Mapping[Hashable, Hashable]], Y | None],
                 cases: Iterable[tuple[X, Y]] = (), right: Callable[[Hashable, Hashable], bool] = eq,
                 kept: Kept[X] | None = None) -> None:
        self._fit, self._asked, self._apart, self._together, self._right = fit, asked, apart, together, right
        self._kept = kept
        self.cases: list[tuple[X, Y]] = []
        self.sent: dict[Hashable, list[tuple[X, Hashable]]] = {}
        self.taken: dict[Hashable, Part[X]] = {}
        self.record: dict[Hashable, list[int]] = {}
        self._whole: Rule | None = None
        self._own: dict[Hashable, Part[X]] = {}
        self._plainer = self._recalled = False
        self.learn(cases)

    def learn(self, cases: Iterable[tuple[X, Y]]) -> None:
        """Hold more cases and fit again; a taken part that is wrong on a new case is amended by it."""
        self.cases.extend(cases)
        self._refit()
        self._amend()

    def _amend(self) -> None:
        """Put over each taken part the held cases it is wrong on (``NCA.amended_right_on_held``): its maker's
        cases are not held here, so it cannot be fitted again, and elsewhere it answers as it did."""
        for place, part in list(self.taken.items()):
            wrong = part.failed(self.held(place))
            if wrong:
                self.taken[place] = Part(place, Amended(part.says, wrong), part.cases + len(wrong), part.asked + len(wrong), part.right)

    def _split(self) -> dict[Hashable, list[tuple[X, Hashable]]]:
        places: dict[Hashable, list[tuple[X, Hashable]]] = {}
        for met, answer in self.cases:
            for place, value in (self._apart(met, answer) or {}).items():
                places.setdefault(place, []).append((met, value))
        return places

    def _refit(self) -> None:
        self._whole = self._fit(None, self.cases) if self.cases else None
        self._own, self._recalled = {}, False
        split = self._split()
        for place in sorted(set(split) | set(self.sent), key=repr):
            cases = split.get(place, []) + self.sent.get(place, [])
            rule = self._kept.tried(place, cases, self._right) if self._kept is not None else None
            self._recalled = self._recalled or rule is not None
            rule = rule or self._fit(place, cases)
            self._own[place] = Part(place, rule, len(cases), self._asked(rule), self._right)
        questions = sum(part.asked for part in self._own.values())
        self._plainer = bool(self._own) and self._whole is not None and questions <= self._asked(self._whole)

    def held(self, place: Hashable) -> list[tuple[X, Hashable]]:
        """The cases held for one place: the learner's own, taken apart, and those sent back to it."""
        return self._split().get(place, []) + self.sent.get(place, [])

    @property
    def by_parts(self) -> bool:
        """Whether the parts are the plainer account, or hold more than the learner's own cases: a part taken, a
        case sent back, or a kept rule."""
        return self._plainer or self._recalled or bool(self.taken) or bool(self.sent)

    def own(self) -> dict[Hashable, Part[X]]:
        """The parts the learner fitted itself, which are what it offers."""
        return dict(self._own)

    def parts(self) -> dict[Hashable, Part[X]]:
        """The part used at each place: one taken from a peer where there is one, else the learner's own."""
        return {**self._own, **self.taken}

    def says(self, met: X) -> Y | None:
        """The answer, by parts where they are used and by the whole rule otherwise."""
        if self.by_parts:
            answer = self._together(met, {place: part.says(met) for place, part in self.parts().items()})
            if answer is not None:
                return answer
        return self._whole(met) if self._whole is not None else None  # type: ignore[return-value]

    def believed(self, peer: Hashable) -> float:
        """How far a peer's parts are believed: the share of those it offered that were right on all that was
        held, one right and one wrong counted before any is seen. A peer never named is believed wholly."""
        right, wrong = self.record.get(peer, (0, 0))
        return 1.0 if peer is None else (right + 1) / (right + wrong + 2)

    def offer(self, part: Part[X], most: int = 2, by: Hashable = None) -> list[tuple[X, Hashable]]:
        """Take a peer's part if it is right on all that is held and has more behind it than the part now used:
        it was made from more cases, or from as many and asks fewer questions. The cases it failed on otherwise
        (none where it was right but had no more behind it). With ``by``, the peer's record is kept, and the
        cases behind its part count at the share the peer is believed (``believed``)."""
        wrong = part.failed(self.held(part.place), most)
        if by is not None:
            self.record.setdefault(by, [0, 0])[bool(wrong)] += 1
        if not wrong:
            now = self.parts().get(part.place)
            if now is None or (-part.cases * self.believed(by), part.asked) < (-now.cases, now.asked):
                self.taken[part.place] = part
        return wrong

    def challenged(self, place: Hashable, cases: Cases) -> None:
        """Add cases a peer sent back for one place and fit again; a part taken at that place is amended."""
        known = self.held(place)
        self.sent.setdefault(place, []).extend(case for case in cases if case not in known)
        self._refit()
        self._amend()


def exchange(learners: Sequence[ByParts[X, Y]], most: int = 2, rounds: int | None = None,
             record: bool = False, leading: bool = False) -> tuple[int, int]:
    """``nca.learning.exchange.exchange`` in Python."""
    parts = cases = done = 0
    quiet = False
    leaders: dict[Hashable, ByParts[X, Y]] = {}
    if leading:
        for learner in learners:
            for place, part in learner.own().items():
                if place not in leaders or part.cases > leaders[place].own()[place].cases:
                    leaders[place] = learner
    while not quiet and (rounds is None or done < rounds):
        quiet, done = True, done + 1
        for maker in learners:
            for receiver in learners:
                if receiver is maker:
                    continue
                for place in maker.own():
                    if leading and leaders[place] is not maker:
                        continue
                    part = maker.own()[place]
                    parts += 1
                    known = maker.held(place)
                    wrong = [case for case in part.failed(receiver.held(place)) if case not in known][:most]
                    if wrong:
                        maker.challenged(place, wrong)
                        cases += len(wrong)
                        quiet = False
    for receiver in learners:
        receiver.taken.clear()
        for name, maker in enumerate(learners):
            if maker is not receiver:
                for place, part in maker.own().items():
                    if not leading:
                        receiver.offer(part, most, by=name if record else None)
                    elif leaders[place] is maker and not part.failed(receiver.held(place), 1):
                        receiver.taken[place] = part
    return parts, cases
