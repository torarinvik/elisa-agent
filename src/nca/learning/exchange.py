"""Rules learned part by part and passed between learners (THEORY §82).

A learner holds cases: what was met and what the world answered. The caller says how an
answer is taken apart into places and put together again, how a rule of one place is
fitted from cases, and how many questions a fitted rule asks. The learner fits a rule
for each place and one rule of whole answers, and answers by the parts where together
they ask no more questions than the whole (§82.1).

A part made by one learner is taken by another only if it is right on every case the
receiver holds (``NCA.taken_part_right_on_held``), and then only if more cases are behind it. A
refused part goes back with cases it failed on, its maker adds them and fits again; no
case is sent back twice, so the exchange ends (``NCA.challenges_bounded``). A taken part
that a later case contradicts is amended: that case's answer on that case, the part's
elsewhere (``NCA.amended_right_on_held``). Where two readings fit all that is held and
differ on an input, that input is the one to ask of the world (``tell_apart``); what no
learner met is not mended by exchange (``NCA.unmet_not_mended``) and is asked for where
most was never met, one thing at a time (``least_met``).

Rules that recur may be kept and tried at a new place before any is fitted there
(``Kept``), so that what was learned at one place is not paid for again at the next.

Where the ways of writing an answer are proposed for the case at hand instead of fitted
(``Proposed``), what is learned is how much each way is believed: the ways that wrote the
right value share one unit of credit a case (``NCA.shared_credit_is_one``), and that table
of belief is taken from a peer place by place under the same check
(``NCA.taken_by_place_right_on_held``; §82.9).

What a case, a place, a rule, a way and a question are is the caller's.
"""

from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from math import inf, log
from operator import eq
from typing import Generic, TypeVar

X = TypeVar("X")
Y = TypeVar("Y")
Rule = Callable[[X], Hashable]
Cases = Sequence[tuple[X, Hashable]]


@dataclass(frozen=True)
class Part(Generic[X]):
    """A rule for one place of an answer, with how much its maker had met when it was made."""

    place: Hashable
    says: Rule
    cases: int
    asked: int
    right: Callable[[Hashable, Hashable], bool] = eq

    def failed(self, held: Cases, most: int | None = None) -> list[tuple[X, Hashable]]:
        """The held cases this part answers wrongly, ``most`` of them at most."""
        wrong: list[tuple[X, Hashable]] = []
        for met, answer in held:
            if not self.right(self.says(met), answer):
                wrong.append((met, answer))
                if most is not None and len(wrong) >= most:
                    break
        return wrong


class Amended(Generic[X]):
    """A rule with the answers of some cases put over it: those cases' answers on them, the rule's elsewhere."""

    def __init__(self, rule: Rule, cases: Cases) -> None:
        self.rule, self.over = rule, dict(cases)

    def __call__(self, met: X) -> Hashable:
        return self.over[met] if met in self.over else self.rule(met)


class Kept(Generic[X]):
    """Rules kept under what makes two of them one, and tried before a new one is fitted (§82.7).

    ``bound`` gives a kept rule as the rule of a place, and ``same`` what two rules share
    when they are one rule met at different places. A rule kept more often is tried first,
    and of those kept as often the one that asks more questions.
    """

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
    """A learner of answers by their parts.

    ``apart`` takes an answer apart into a mapping from places to values, or ``None``
    where it cannot be taken apart; ``together`` puts one back from such a mapping, or
    gives ``None``. ``fit`` makes the rule of a place from its cases, and the rule of whole
    answers where the place is ``None``; ``asked`` counts a rule's questions.
    ``right`` says whether what a rule gives is right for what a case holds, where a case
    may hold more than one way of being right; it is equality otherwise. With ``kept``, a
    kept rule that is right on a place's cases is that place's rule, and none is fitted.
    """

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


Seen = Mapping[Hashable, float]
Credit = Mapping[tuple[Hashable, Hashable], float]


class Proposed(Generic[X]):
    """Ways of writing an answer proposed for the case at hand, and how much each is believed (§82.9).

    ``propose(place, met)`` gives the ways that may write the answer of ``met`` at ``place``,
    each with the value it writes; ``first(way)`` is what a way is believed before any case.
    A way may come with a third thing, how many times the case at hand bore it out; a way borne
    out fewer times than the most borne out of its case is then believed less at first, by
    ``chance`` for each time fewer (§82.11).
    A place may be anything hashable but ``None``, which stands for anywhere. ``wider(place)``
    gives the places a place lies in, the nearest first; belief at a place is drawn towards
    each in turn before anywhere (§82.12).

    With ``trust`` belief anywhere counts places and not cases: a place has one vote however
    many cases it holds, and the first guess counts for ``trust`` places. Given several, the
    first is held until two groups of places were met and then the one is kept under which
    what was met elsewhere would best have foretold each group (§82.14). With ``parts`` a way
    is made of parts, each ``(slot, kind)``; ``first`` is then asked of a part, and a way is
    believed at first by the credit of its parts in the ways believed anywhere, with
    ``first`` counting for ``hold`` parts a slot (§82.15).
    """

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
        for at, way in {*self.credit, *credit}:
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
                for at, way in {*self.credit, *credit} if at is None}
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


def exchange(learners: Sequence[ByParts[X, Y]], most: int = 2, rounds: int | None = None,
             record: bool = False, leading: bool = False) -> tuple[int, int]:
    """Let every learner show every part to every other until nothing is sent back, or ``rounds`` are over;
    then let each take, at every place, the part with most cases behind it.

    Returns how many parts and how many cases were sent. A case is sent back only if its
    maker does not hold it, and is held from then on, so the cases sent are at most those
    held between the learners at each place, whatever the fitting. Where the fitting gives
    a rule right on all its cases, nothing is sent back only once every part is right on
    all that every learner holds, and which is used is then a choice between rules that
    the cases held do not tell apart. With ``record``, each learner keeps for each other,
    named by its place among ``learners``, how many of the parts it offered at the end
    were right on all that was held, and believes its later parts by that record (§32).
    With ``leading``, only one part at each place is shown round and sent back, that of the
    learner with most cases there, and the others take it: the cases sent are then those
    that mend one rule a place and not one rule a learner (§82.4).
    """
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


def tell_apart(one: Callable[[X], Hashable], other: Callable[[X], Hashable], pool: Iterable[X]) -> X | None:
    """The first input of a pool on which two readings differ: one answer of the world there refutes one of them."""
    for met in pool:
        if one(met) != other(met):
            return met
    return None


def least_met(pool: Sequence[X], met: Iterable[X], read: Callable[[X], Iterable[Hashable]], count: int,
              where: Callable[[Hashable], Hashable] | None = None) -> list[X]:
    """Up to ``count`` inputs of a pool to ask of the world, each the one in which most is read that was never met.

    ``read`` gives what is read of an input. An input is chosen while some reading of it
    was never met, in the held cases or in an input chosen before it. With ``where``, which
    says what a reading is a reading of, an input whose unmet readings are all of one thing
    is chosen before any other, so that what the answer changes can be laid to that thing.
    """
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
