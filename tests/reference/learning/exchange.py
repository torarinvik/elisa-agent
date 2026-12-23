"""The Python references of the native parts of ``nca.learning.exchange``."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Sequence
from math import inf, log
from typing import Generic, TypeVar

from nca.learning.exchange import Credit, Seen

X = TypeVar("X")


class Proposed(Generic[X]):
    """``nca.learning.exchange.Proposed`` in Python."""

    def __init__(self, propose: Callable[[Hashable, X], Iterable[tuple[Hashable, ...]]],
                 first: Callable[[Hashable], float], weight: float = 3.0, rounds: int = 3,
                 chance: float = 1.0, wider: Callable[[Hashable], Iterable[Hashable]] = lambda place: (),
                 parts: Callable[[Hashable], Iterable[tuple[Hashable, Hashable]]] | None = None,
                 hold: float = 10.0, trust: float | Sequence[float] | None = None) -> None:
        self.propose, self.first, self.weight, self.rounds, self.chance = propose, first, weight, rounds, chance
        self.wider, self.parts, self.hold = wider, parts, hold
        self.trusts: tuple[float, ...] = () if trust is None else (
            (float(trust),) if isinstance(trust, int | float) else tuple(trust))
        self.trust = self.trusts[0] if self.trusts else 0.0
        self.cases: list[tuple[Hashable, X, Hashable]] = []
        self.found: list[list[tuple[Hashable, Hashable, int]]] = []
        self.credit: dict[tuple[Hashable, Hashable], float] = {}
        self.seen: dict[Hashable, float] = {}
        self.given: tuple[dict[tuple[Hashable, Hashable], float], dict[Hashable, float]] = ({}, {})
        self.votes: dict[Hashable, float] = {}
        self.apart: dict[Hashable, tuple[dict[Hashable, float], int]] = {}
        self.places = 0
        self.shares: tuple[dict[tuple[Hashable, Hashable], float], dict[Hashable, float]] = ({}, {})
        self.guessed: dict[Hashable, float] = {}
        self.fitted = (0, 0)

    def proposed(self, place: Hashable, met: X) -> list[tuple[Hashable, Hashable, int]]:
        """The ways proposed for a case, each with its value and how many times fewer the case
        bore it out than the most borne out among them."""
        found = [(one[0], one[1], one[2] if len(one) > 2 else 0) for one in self.propose(place, met)]
        most = max((borne for _, _, borne in found), default=0)
        return [(way, written, most - borne) for way, written, borne in found]

    def guess(self, way: Hashable) -> float:
        """What a way is believed before any case: ``first`` of it, or with ``parts`` the product
        of its parts' shares, a part's share being its credit among the parts of its slot drawn
        towards ``first`` of the part (§82.15)."""
        if self.parts is None:
            return self.first(way)
        if way not in self.guessed:
            credit, slots = self.shares
            belief = 1.0
            for part in self.parts(way):
                belief *= (credit.get(part, 0.0) + self.hold * self.first(part)) / (slots.get(part[0], 0.0) + self.hold)
            self.guessed[way] = belief
        return self.guessed[way]

    def group(self, place: Hashable) -> Hashable:
        """The widest place a place lies in, or the place itself."""
        return [place, *self.wider(place)][-1]

    def anywhere(self, way: Hashable, fewer: int = 0, without: Hashable = None, trust: float | None = None) -> float:
        """The belief in a way where no place speaks. Without ``trust`` it is the way's share of
        all cases, drawn towards the first guess. With it every place has one vote, split among
        its ways by their credit there, and the first guess counts for ``trust`` places (§82.14);
        ``without`` leaves the votes of one group of places out."""
        guess = self.guess(way) * self.chance ** fewer
        if not self.trusts:
            credit, seen = self.given
            return ((self.credit.get((None, way), 0.0) + credit.get((None, way), 0.0) + self.weight * guess)
                    / (self.seen.get(None, 0.0) + seen.get(None, 0.0) + self.weight))
        trust = self.trust if trust is None else trust
        votes, places = self.votes.get(way, 0.0), self.places
        if without in self.apart:
            votes, places = votes - self.apart[without][0].get(way, 0.0), places - self.apart[without][1]
        return (votes + trust * guess) / (places + trust)

    def believed(self, place: Hashable, way: Hashable, fewer: int = 0) -> float:
        """The belief in a way at a place: its credit there, drawn towards its credit at each
        wider place and then anywhere while few cases were seen, and that towards what it was
        believed at first, which is less by ``chance`` for each of the ``fewer`` times the case
        bore it out."""
        credit, seen = self.given
        belief = self.anywhere(way, fewer)
        for at in reversed([place, *self.wider(place)]):
            belief = ((self.credit.get((at, way), 0.0) + credit.get((at, way), 0.0) + self.weight * belief)
                      / (self.seen.get(at, 0.0) + seen.get(at, 0.0) + self.weight))
        return belief

    def _tally(self) -> None:
        """Count the votes of the places that lie in no other place met, and pass what is
        believed anywhere on to the parts of the ways."""
        credit, seen = self.given
        met = {place for place in (*self.seen, *seen) if place is not None}
        inner = met - {outer for place in met for outer in self.wider(place)}
        self.votes, self.apart, self.places = {}, {}, len(inner)
        for place in inner:
            votes, count = self.apart.get(self.group(place), ({}, 0))
            self.apart[self.group(place)] = (votes, count + 1)
        for at, way in dict.fromkeys((*self.credit, *credit)):
            cases = self.seen.get(at, 0.0) + seen.get(at, 0.0)
            if at in inner and cases > 0:
                vote = (self.credit.get((at, way), 0.0) + credit.get((at, way), 0.0)) / cases
                self.votes[way] = self.votes.get(way, 0.0) + vote
                mine = self.apart[self.group(at)][0]
                mine[way] = mine.get(way, 0.0) + vote
        self.guessed = {}
        if self.parts is not None:
            held = self.votes if self.trusts else {
                way: self.credit.get((None, way), 0.0) + credit.get((None, way), 0.0)
                for at, way in dict.fromkeys((*self.credit, *credit)) if at is None}
            shares: dict[tuple[Hashable, Hashable], float] = {}
            slots: dict[Hashable, float] = {}
            for way, share in held.items():
                for part in self.parts(way):
                    shares[part] = shares.get(part, 0.0) + share
                    slots[part[0]] = slots.get(part[0], 0.0) + share
            self.shares = (shares, slots)

    def _fit(self) -> None:
        """Keep, of the trusts offered, the one under which the right ways of the cases held
        would have been believed most among those proposed, each case judged with the votes of
        its own group left out; anew when a group is new or the cases grew by three tenths. The
        trust held stays unless another is likelier."""
        groups, cases = self.fitted
        if len(self.trusts) < 2 or len(self.apart) < 2 or (len(self.apart) == groups and 10 * len(self.cases) < 13 * cases):
            return
        self.fitted = (len(self.apart), len(self.cases))
        best, kept = -inf, self.trust
        for trust in sorted(self.trusts, key=lambda one: one != self.trust):
            likely = 0.0
            for (place, _, value), ways in zip(self.cases, self.found, strict=True):
                group = self.group(place)
                held = [(self.anywhere(way, fewer, group, trust), written == value) for way, written, fewer in ways]
                right, every = sum(belief for belief, good in held if good), sum(belief for belief, _ in held)
                if right > 0 and every > 0:
                    likely += log(right / every)
            if best == -inf or likely > best + 1e-9 * abs(best):
                best, kept = likely, trust
        self.trust = kept

    def learn(self, cases: Iterable[tuple[Hashable, X, Hashable]]) -> None:
        """Add cases (a place, what was met, the right value) and share the credit of every
        case held anew: one unit a case among the ways that wrote its value, each by its belief."""
        self.cases += list(cases)
        self.found += [self.proposed(place, met) for place, met, _ in self.cases[len(self.found):]]
        right = [(place, [(way, fewer) for way, written, fewer in ways if written == value])
                 for (place, _, value), ways in zip(self.cases, self.found, strict=True)]
        for _ in range(self.rounds):
            credit: dict[tuple[Hashable, Hashable], float] = {}
            seen: dict[Hashable, float] = {}
            for place, ways in right:
                held = [self.believed(place, way, fewer) for way, fewer in ways]
                if not ways or sum(held) <= 0:
                    continue
                within = (place, *self.wider(place), None)
                for (way, _), belief in zip(ways, held, strict=True):
                    for at in within:
                        credit[at, way] = credit.get((at, way), 0.0) + belief / sum(held)
                for at in within:
                    seen[at] = seen.get(at, 0.0) + 1
            self.credit, self.seen = credit, seen
            if self.trusts or self.parts is not None:
                self._tally()
        self._fit()

    def writes(self, place: Hashable, met: X) -> Hashable | None:
        """The value with the most belief behind it among the ways proposed, or ``None`` where
        none is proposed."""
        behind: dict[Hashable, float] = {}
        for way, written, fewer in self.proposed(place, met):
            behind[written] = behind.get(written, 0.0) + self.believed(place, way, fewer)
        return max(behind, key=lambda written: (behind[written], repr(written))) if behind else None

    def table(self) -> tuple[Seen, Credit]:
        """What this learner believes, its own and what it was given, for a peer to take: the
        cases seen at each place and anywhere, and the credit of each way there."""
        credit, seen = dict(self.given[0]), dict(self.given[1])
        for key, share in self.credit.items():
            credit[key] = credit.get(key, 0.0) + share
        for place, count in self.seen.items():
            seen[place] = seen.get(place, 0.0) + count
        return seen, credit

    def _alone(self, rows: Credit, seen: Seen, cases: list[int]) -> set[int]:
        """Which of the held cases (by their number) a table writes right standing by itself on
        the first guess."""
        judge: Proposed[X] = Proposed(self.propose, self.first, self.weight, self.rounds, self.chance, self.wider,
                                      self.parts, self.hold, self.trust if self.trusts else None)
        judge.given = (dict(rows), dict(seen))
        judge._tally()
        return {at for at in cases if judge.writes(self.cases[at][0], self.cases[at][1]) == self.cases[at][2]}

    def take(self, seen: Seen, credit: Credit) -> tuple[Hashable, ...]:
        """Take a peer's table place by place, anywhere first. A place's rows are left out if,
        standing alone, they write right fewer of the cases held at that place than the first
        guess does (§82.13), or if a case held here that was written right would then be
        written wrong. If more of the places with cases held failed standing alone than stood,
        on at least two different cases, nothing of the table is taken. Gives the places left
        out. What is taken stays through later learning."""
        refused: list[Hashable] = []
        before_all, judged, failed = (dict(self.given[0]), dict(self.given[1])), 0, 0
        witnesses: set[int] = set()
        for place in sorted(seen, key=lambda one: (one is not None, repr(one))):
            rows = {key: share for key, share in credit.items() if key[0] == place}
            held = [at for at, case in enumerate(self.cases)
                    if place is None or place == case[0] or place in self.wider(case[0])]
            judged += bool(held)
            alone, guess = self._alone(rows, {place: seen[place]}, held), self._alone({}, {}, held)
            if len(alone) < len(guess):
                refused.append(place)
                failed += 1
                witnesses |= guess - alone
                continue
            before = [self.writes(at, met) == value for at, met, value in self.cases]
            kept = (dict(self.given[0]), dict(self.given[1]))
            self.given[1][place] = self.given[1].get(place, 0.0) + seen[place]
            for (at, way), share in credit.items():
                if at == place:
                    self.given[0][at, way] = self.given[0].get((at, way), 0.0) + share
            self._tally()
            if any(was and self.writes(at, met) != value for was, (at, met, value) in zip(before, self.cases, strict=True)):
                self.given = kept
                self._tally()
                refused.append(place)
        if 2 * failed > judged and len(witnesses) >= 2:
            self.given = before_all
            self._tally()
            return tuple(sorted(seen, key=lambda one: (one is not None, repr(one))))
        return tuple(refused)


def least_met(pool: Sequence[X], met: Iterable[X], read: Callable[[X], Iterable[Hashable]], count: int,
              where: Callable[[Hashable], Hashable] | None = None) -> list[X]:
    """``nca.learning.exchange.least_met`` in Python."""
    seen: set[Hashable] = set()
    for one in met:
        seen.update(read(one))
    chosen: list[X] = []
    left = list(pool)
    while left and len(chosen) < count:
        news = [set(read(one)) - seen for one in left]
        if not any(news):
            break
        of_one = [where is None or len({where(reading) for reading in new}) == 1 for new in news]
        best = max(range(len(left)), key=lambda at: (bool(news[at]) and of_one[at], len(news[at])))
        seen.update(read(left[best]))
        chosen.append(left.pop(best))
    return chosen
