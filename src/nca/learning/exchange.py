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

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from operator import eq
from types import MappingProxyType
from typing import Any, Generic, TypeVar

from nca import native
from nca.held import Held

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
        cases, wrong = list(held), []  # type: tuple[list[tuple[X, Hashable]], list[tuple[X, Hashable]]]
        native.required("parts").failing_cases(self.says, _same(self.right), cases, len(cases) + 1 if most is None else most, wrong)
        return wrong


class Amended(Generic[X]):
    """A rule with the answers of some cases put over it: those cases' answers on them, the rule's elsewhere."""

    def __init__(self, rule: Rule, cases: Cases) -> None:
        self.rule, self.over = rule, dict(cases)

    def __call__(self, met: X) -> Hashable:
        return self.over[met] if met in self.over else self.rule(met)


class _KeptOrder:
    """The order in which kept rules are tried, which every learner that tries them shares."""

    def __init__(self) -> None:
        self.held = native.required("parts").kept_rules()

    def __getstate__(self) -> bytes:
        return native.required("parts").saved_rules(self.held)

    def __setstate__(self, state: bytes) -> None:
        kernel = native.required("parts")
        try:
            self.held = kernel.resumed_rules(state)
        except kernel.SavedLearnerError as error:
            raise ValueError("the saved rules are damaged") from error


class Kept(Generic[X]):
    """Rules kept under what makes two of them one, and tried before a new one is fitted (§82.7).

    ``bound`` gives a kept rule as the rule of a place, and ``same`` what two rules share
    when they are one rule met at different places. A rule kept more often is tried first,
    and of those kept as often the one that asks more questions.
    """

    def __init__(self, bound: Callable[[Rule, Hashable], Rule], same: Callable[[Rule], Hashable],
                 asked: Callable[[Rule], int]) -> None:
        self._native = native.required("parts")
        self._bound, self._same, self._asked = bound, same, asked
        self._numbers: dict[Hashable, int] = {}
        self._kept: list[Rule] = []
        self._order = _KeptOrder()

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the rules, their order, and what the caller gave."""
        return self.__dict__ | {"_native": None}

    def __setstate__(self, state: dict[str, Any]) -> None:
        self.__dict__.update(state, _native=native.required("parts"))

    @property
    def rules(self) -> Mapping[Hashable, Rule]:
        """The rules kept, by what makes two of them one."""
        return MappingProxyType(dict(zip(self._numbers, self._kept, strict=True)))

    @property
    def times(self) -> Mapping[Hashable, int]:
        """How often each was kept."""
        return MappingProxyType(dict(zip(self._numbers, self._native.times(self._order.held), strict=True)))

    def keep(self, rule: Rule) -> None:
        """Keep a rule, or count once more a rule already kept."""
        name = self._same(rule)
        fresh = name not in self._numbers
        self._native.keep(self._order.held, self._numbers.get(name, len(self._kept)), self._asked(rule) if fresh else 0)
        if fresh:
            self._numbers[name] = len(self._kept)
            self._kept.append(rule)

    def tried(self, place: Hashable, cases: Cases, right: Callable[[Hashable, Hashable], bool] = eq) -> Rule | None:
        """The first kept rule that, as the rule of this place, is right on every case; ``None`` if none is."""
        rules: list[Any] = [None]
        held = (rules, list(cases), {}, {}, [place], {}, [], [], self._kept, None, self._asked, None, _same(right), self._bound)
        return rules[0][0] if self._native.tried(self._order.held, len(held[1]), (held,), None) else None


class ByParts(Held, Generic[X, Y], decided=("believed", "held", "parts")):
    """A learner of answers by their parts.

    ``apart`` takes an answer apart into a mapping from places to values, or ``None``
    where it cannot be taken apart; ``together`` puts one back from such a mapping, or
    gives ``None``. ``fit`` makes the rule of a place from its cases, and the rule of whole
    answers where the place is ``None``; ``asked`` counts a rule's questions.
    ``right`` says whether what a rule gives is right for what a case holds, where a case
    may hold more than one way of being right; it is equality otherwise. With ``kept``, a
    kept rule that is right on a place's cases is that place's rule, and none is fitted.

    Cases and rules are kept here and the learning is native. ``apart`` is asked once for each case, and what is met
    must be hashable to be compared with what a peer met.
    """

    def __init__(self, fit: Callable[[Hashable, Cases], Rule], asked: Callable[[Rule], int],
                 apart: Callable[[X, Y], Mapping[Hashable, Hashable] | None],
                 together: Callable[[X, Mapping[Hashable, Hashable]], Y | None],
                 cases: Iterable[tuple[X, Y]] = (), right: Callable[[Hashable, Hashable], bool] = eq,
                 kept: Kept[X] | None = None) -> None:
        self._native = native.required("parts")
        self._together, self._right = together, right
        self.cases: list[tuple[X, Y]] = []
        self._learner = self._native.part_learner(0)
        self._kept = _KeptOrder() if kept is None else kept._order
        self._rules: list[Any] = [None, None]
        self._cases: list[tuple[X, Hashable]] = []
        self._places: list[Hashable] = []
        self._place_numbers: dict[Hashable, int] = {}
        self._peers: dict[Hashable, int] = {}
        # In the order that the kernel reads them in (`PartsHeld`).
        self._held = (self._rules, self._cases, {}, {}, self._places, self._place_numbers, [], self.cases,
                      [] if kept is None else kept._kept, fit, asked, apart, _same(right), None if kept is None else kept._bound)
        self.learn(cases)

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the learner as bytes, the cases and the rules, and what the caller gave."""
        return self.__dict__ | {"_native": None, "_learner": self._native.saved(self._learner)}

    def __setstate__(self, state: dict[str, Any]) -> None:
        kernel = native.required("parts")
        try:
            learner = kernel.resumed(state["_learner"])
        except kernel.SavedLearnerError as error:
            raise ValueError("the saved learner is damaged") from error
        self.__dict__.update(state, _native=kernel, _learner=learner)

    def learn(self, cases: Iterable[tuple[X, Y]]) -> None:
        """Hold more cases and fit again; a taken part that is wrong on a new case is amended by it."""
        fresh = list(map(tuple, cases))
        self._native.hold(self._learner, self._held, fresh)
        self.cases.extend(fresh)
        self._native.fit(self._learner, self._kept.held, (self._held,), None)

    def _place(self, place: Hashable) -> int:
        return self._native.place_number(self._learner, self._held, place)

    def held(self, place: Hashable) -> list[tuple[X, Hashable]]:
        """The cases held for one place: the learner's own, taken apart, and those sent back to it."""
        number = self._place_numbers.get(place)
        return [] if number is None else [self._cases[case] for case in self._native.held_cases(self._learner, number)]

    @property
    def sent(self) -> Mapping[Hashable, list[tuple[X, Hashable]]]:
        """The cases that peers sent back, by place."""
        rows = _rows(self._native.sent_rows(self._learner), 2)
        return MappingProxyType({self._places[place]: [self._cases[case] for at, case in rows if at == place]
                                 for place in self._native.sent_places(self._learner)})

    @property
    def taken(self) -> Mapping[Hashable, Part[X]]:
        """The parts taken from peers, with the cases that stand over them."""
        standing = _rows(self._native.standing_rows(self._learner), 2)
        return MappingProxyType({self._places[place]: self._taken(place, cases, asked,
                                                                  [self._cases[case] for at, case in standing if at == place])
                                 for place, cases, asked in _rows(self._native.part_rows(self._learner, True), 3)})

    def _taken(self, place: int, cases: int, asked: int, over: Cases) -> Part[X]:
        says, same, *offered = self._rules[3 + 2 * place]
        if offered and not over:
            return offered[0]
        return Part(self._places[place], Amended(says, over) if over else says, cases, asked, eq if same is None else same)

    @property
    def record(self) -> Mapping[Hashable, list[int]]:
        """How many of the parts that each peer offered were right on all that was held, and how many were not."""
        rows = _rows(self._native.records(self._learner), 2)
        return MappingProxyType({peer: list(rows[number]) for peer, number in self._peers.items()
                                 if number < len(rows) and any(rows[number])})

    @property
    def by_parts(self) -> bool:
        """Whether the parts are the plainer account, or hold more than the learner's own cases: a part taken, a
        case sent back, or a kept rule."""
        return self._native.by_parts(self._learner)

    def own(self) -> dict[Hashable, Part[X]]:
        """The parts the learner fitted itself, which are what it offers."""
        return {self._places[place]: Part(self._places[place], self._rules[2 + 2 * place][0], cases, asked, self._right)
                for place, cases, asked in _rows(self._native.part_rows(self._learner, False), 3)}

    def parts(self) -> dict[Hashable, Part[X]]:
        """The part used at each place: one taken from a peer where there is one, else the learner's own."""
        return {**self.own(), **self.taken}

    def says(self, met: X) -> Y | None:
        """The answer, by parts where they are used and by the whole rule otherwise."""
        if self._native.by_parts(self._learner):
            parts: dict[Hashable, Hashable] = {}
            self._native.answer_parts(self._learner, self._held, met, parts)
            answer = self._together(met, parts)
            if answer is not None:
                return answer
        return self._rules[0][0](met) if self._rules[0] is not None else None

    def believed(self, peer: Hashable) -> float:
        """How far a peer's parts are believed: the share of those it offered that were right on all that was
        held, one right and one wrong counted before any is seen. A peer never named is believed wholly."""
        return self._native.believed(self._learner, -1 if peer is None else self._peers.get(peer, len(self._peers)))

    def _peer(self, peer: Hashable) -> int:
        return -1 if peer is None else self._peers.setdefault(peer, len(self._peers))

    def offer(self, part: Part[X], most: int = 2, by: Hashable = None) -> list[tuple[X, Hashable]]:
        """Take a peer's part if it is right on all that is held and has more behind it than the part now used:
        it was made from more cases, or from as many and asks fewer questions. The cases it failed on otherwise
        (none where it was right but had no more behind it). With ``by``, the peer's record is kept, and the
        cases behind its part count at the share the peer is believed (``believed``)."""
        place = self._place(part.place)
        self._rules[1] = (part.says, _same(part.right), part)
        try:
            self._native.offer(self._learner, place, part.cases, part.asked, self._peer(by), max(most, 1), (self._held,), None)
        finally:
            self._rules[1] = None
        return [self._cases[case] for case in self._native.wrong_cases(self._learner)]

    def challenged(self, place: Hashable, cases: Cases) -> None:
        """Add cases a peer sent back for one place and fit again; a part taken at that place is amended."""
        numbers = self._native.case_numbers(self._learner, self._held, list(map(tuple, cases)))
        self._native.challenge(self._learner, self._kept.held, self._place(place), numbers, (self._held,), None)


def _same(right: Callable[[Hashable, Hashable], bool]) -> Callable[[Hashable, Hashable], bool] | None:
    """What the kernel judges values by: ``None`` stands for equality."""
    return None if right is eq else right


def _rows(numbers: Sequence[int], width: int) -> list[tuple[int, ...]]:
    return list(zip(*[iter(numbers)] * width, strict=True))


Seen = Mapping[Hashable, float]
Credit = Mapping[tuple[Hashable, Hashable], float]


_MOST_ASKED = 65536
"""How many names of what was only asked about are held at once."""
_UNNAMED = -2
"""The kernel's answer where a place or a way proposed has no number yet."""


class Proposed(Held, Generic[X],
               decided=("anywhere", "believed", "chance", "group", "guess", "hold", "proposed", "rounds", "trusts", "weight",
                        "writes")):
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
        self.propose, self.first, self.wider, self.parts = propose, first, wider, parts
        self._native = native.required("credit")
        trusts = () if trust is None else (trust,) if isinstance(trust, int | float) else trust
        try:
            self._learner = self._native.credit_learner(weight, rounds, chance, parts is not None, hold, array("d", trusts))
        except self._native.CreditError:
            raise ValueError("the weight, the hold and every trust must be positive, and the rounds not negative") from None
        self.cases: list[tuple[Hashable, X, Hashable]] = []
        self._places: dict[Hashable, int] = {None: 0}
        self._ways: dict[Hashable, int] = {}
        self._kinds: dict[Hashable, int] = {}
        self._slots: dict[Hashable, int] = {}
        self._learned = (1, 0, 0, 0)

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the learner as bytes, and what the caller gave."""
        return self.__dict__ | {"_native": None, "_learner": self._native.saved(self._learner)}

    def __setstate__(self, state: dict[str, Any]) -> None:
        kernel = native.required("credit")
        try:
            learner = kernel.resumed(state["_learner"])
        except kernel.SavedLearnerError as error:
            raise ValueError("the saved learner is damaged") from error
        self.__dict__.update(state, _native=kernel, _learner=learner)

    def _place(self, place: Hashable) -> int:
        """The kernel's number for a place, which it and the places it lies in get when first met."""
        if place not in self._places:
            fresh = {place: len(self._places)}
            rows, ends, queue = array("q"), array("q"), [place]
            for one in queue:
                for wide in self.wider(one):
                    if wide not in self._places and wide not in fresh:
                        fresh[wide] = len(self._places) + len(fresh)
                        queue.append(wide)
                    rows.append(fresh[wide] if wide in fresh else self._places[wide])
                ends.append(len(rows))
            self._native.add_places(self._learner, rows, ends)
            self._places |= fresh
        return self._places[place]

    def _way(self, way: Hashable) -> int:
        """The kernel's number for a way, which is asked for its first guess or its parts when first met."""
        if way not in self._ways:
            first, parts = (self.first(way), ()) if self.parts is None else (0.0, map(self._part, self.parts(way)))
            self._native.add_way(self._learner, first, array("q", parts))
            self._ways[way] = len(self._ways)
        return self._ways[way]

    def _part(self, part: tuple[Hashable, Hashable]) -> int:
        if part not in self._kinds:
            slot = self._slots.get(part[0], len(self._slots))
            self._native.add_part(self._learner, slot, self.first(part))
            self._slots.setdefault(part[0], slot)
            self._kinds[part] = len(self._kinds)
        return self._kinds[part]

    def _name(self, found: Sequence[tuple[Hashable, ...]], at: int = 0) -> int:
        """Number the ways that proposals or rows hold."""
        return len([self._way(way) for way in dict.fromkeys([one[at] for one in found]) if way not in self._ways])

    def _proposed(self, cases: list[tuple[Hashable, X, Hashable]], ordered: bool) -> Any:
        """The kernel's table of cases with the ways proposed for them."""
        return self._native.proposed_cases(cases, self.propose, self._places, self._ways, ordered, self._place, self._name)

    def _keep_names(self) -> None:
        """Keep the names given so far, which the kernel's tables may now hold."""
        self._learned = (len(self._places), len(self._ways), len(self._kinds), len(self._slots))

    def _forget_names(self) -> None:
        """Forget the names of what was only asked about once these are many, so that long use takes no more memory."""
        if len(self._places) + len(self._ways) > self._learned[0] + self._learned[1] + _MOST_ASKED:
            named = (self._places, self._ways, self._kinds, self._slots)
            self._native.forget_names(self._learner, *self._learned[:3])
            for names, count in zip(named, self._learned, strict=True):
                while len(names) > count:
                    names.popitem()

    def learn(self, cases: Iterable[tuple[Hashable, X, Hashable]]) -> None:
        """Add cases (a place, what was met, the right value) and share the credit of every
        case held anew: one unit a case among the ways that wrote its value, each by its belief."""
        fresh = list(cases)
        self._native.learn_cases(self._learner, self._proposed(fresh, False))
        self.cases += fresh
        self._keep_names()

    def guess(self, way: Hashable) -> float:
        """What a way is believed before any case: ``first`` of it, or with ``parts`` the product
        of its parts' shares, a part's share being its credit among the parts of its slot drawn
        towards ``first`` of the part (§82.15)."""
        self._forget_names()
        return self._native.guessed(self._learner, self._way(way))

    def believed(self, place: Hashable, way: Hashable, fewer: int = 0) -> float:
        """The belief in a way at a place: its credit there, drawn towards its credit at each
        wider place and then anywhere while few cases were seen, and that towards what it was
        believed at first, which is less by ``chance`` for each of the ``fewer`` times the case
        bore it out."""
        self._forget_names()
        return self._native.believed(self._learner, self._place(place), self._way(way), fewer)

    def writes(self, place: Hashable, met: X) -> Hashable | None:
        """The value with the most belief behind it among the ways proposed, or ``None`` where
        none is proposed."""
        found = tuple(self.propose(place, met))
        best = self._native.write_case(self._learner, place, found, self._places, self._ways)
        if best == _UNNAMED:
            self._forget_names()
            self._place(place)
            self._name(found)
            best = self._native.write_case(self._learner, place, found, self._places, self._ways)
        return found[best][1] if best >= 0 else None

    @property
    def trust(self) -> float:
        """For how many places the first guess counts, or 0 where belief anywhere counts cases."""
        return self._native.credit_trust(self._learner)

    @property
    def votes(self) -> Mapping[Hashable, float]:
        """The votes that each way has of the places met."""
        ways = list(self._ways)
        return MappingProxyType({ways[way]: vote for way, vote in zip(
            self._native.voted_ways(self._learner), self._native.way_votes(self._learner), strict=True)})

    @property
    def credit(self) -> Mapping[tuple[Hashable, Hashable], float]:
        """The credit of each way at each place by the cases held."""
        return MappingProxyType(self._table(True, False)[1])

    @property
    def seen(self) -> Mapping[Hashable, float]:
        """The cases held that some way wrote right, at each place and anywhere."""
        return MappingProxyType(self._table(True, False)[0])

    def table(self) -> tuple[Seen, Credit]:
        """What this learner believes, its own and what it was given, for a peer to take: the
        cases seen at each place and anywhere, and the credit of each way there."""
        return self._table(True, True)

    def _table(self, own: bool, given: bool) -> tuple[dict[Hashable, float], dict[tuple[Hashable, Hashable], float]]:
        rows, kernel = self._native.credit_rows(), self._native
        kernel.add_credit(rows, self._learner, own, given)
        places, ways = list(self._places), list(self._ways)
        seen = {places[place]: count for place, count in zip(kernel.seen_places(rows), kernel.seen_counts(rows), strict=True)}
        return seen, {(places[place], ways[way]): share for place, way, share in zip(
            kernel.row_places(rows), kernel.row_ways(rows), kernel.row_shares(rows), strict=True)}

    def take(self, seen: Seen, credit: Credit) -> tuple[Hashable, ...]:
        """Take a peer's table place by place, anywhere first. A place's rows are left out if,
        standing alone, they write right fewer of the cases held at that place than the first
        guess does (§82.13), or if a case held here that was written right would then be
        written wrong. If more of the places with cases held failed standing alone than stood,
        on at least two different cases, nothing of the table is taken. Gives the places left
        out. What is taken stays through later learning."""
        if not seen:
            return ()
        places = sorted(seen, key=lambda one: (one is not None, repr(one)))
        rows = [key for key in credit if key[0] in seen]
        proposed = self._proposed(self.cases, True)
        for place in places:
            self._place(place)
        self._name(rows, 1)
        refused = array("q", bytes(8 * len(places)))
        left = self._native.take_credit(
            self._learner, array("q", [self._places[place] for place in places]), array("d", [seen[place] for place in places]),
            array("q", [self._places[place] for place, _ in rows]), array("q", [self._ways[way] for _, way in rows]),
            array("d", [credit[key] for key in rows]), proposed, refused)
        self._keep_names()
        names = list(self._places)
        return tuple([names[place] for place in refused[:left]])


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
    kernel = native.required("parts")
    if most < 0:
        raise ValueError("the cases sent back with a part may not be fewer than none")
    held = tuple([learner._held for learner in learners])
    for number, learner in enumerate(learners):
        kernel.join(learner._learner, number, held)
    counts = array("q", [0, 0])
    try:
        kernel.exchange(array("Q", [kernel.address(learner._learner) for learner in learners]),
                        array("Q", [kernel.kept_address(learner._kept.held) for learner in learners]),
                        array("q", [learner._peer(maker) for learner in learners for maker in range(len(learners))] if record else []),
                        most, -1 if rounds is None else max(rounds, 0), record, leading, counts,
                        held, None)
    finally:
        for learner in learners:
            kernel.leave(learner._learner)
    return counts[0], counts[1]


def tell_apart(one: Callable[[X], Hashable], other: Callable[[X], Hashable], pool: Iterable[X]) -> X | None:
    """The first input of a pool on which two readings differ: one answer of the world there refutes one of them."""
    told: list[X] = []
    native.required("parts").tell_apart(one, other, pool, told)
    return told[0] if told else None


def least_met(pool: Sequence[X], met: Iterable[X], read: Callable[[X], Iterable[Hashable]], count: int,
              where: Callable[[Hashable], Hashable] | None = None) -> list[X]:
    """Up to ``count`` inputs of a pool to ask of the world, each the one in which most is read that was never met.

    ``read`` gives what is read of an input. An input is chosen while some reading of it
    was never met, in the held cases or in an input chosen before it. With ``where``, which
    says what a reading is a reading of, an input whose unmet readings are all of one thing
    is chosen before any other, so that what the answer changes can be laid to that thing.
    """
    kernel = native.required("credit")
    return [pool[place] for place in kernel.least_met(tuple(pool), tuple(met), read, where, {}, {}, count)]
