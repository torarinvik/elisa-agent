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

What a case, a place, a rule and a question are is the caller's.
"""

from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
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
