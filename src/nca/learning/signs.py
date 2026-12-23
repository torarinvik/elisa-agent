"""Ways of answering believed by the signs a case shows (THEORY §82.16–§82.19).

A case is something met and the answer the world gave. The caller proposes, for what was
met, ways of answering with the value each gives; a way is a tuple of parts, each a
``(slot, kind)``. The ways that gave a case's answer share one unit of credit, each by
its belief (§82.9), and pass it to their parts (§82.15).

A part's belief is not one number for all cases. A case shows signs, and a sign may do one
of two things in a slot. It may lean: the credit of each part in the cases showing it is
kept, and the part is believed by how much oftener the sign stands with it than at all
(``NCA.sign_apart_leaves_belief``), raised to how much the sign decides in the slot
(``NCA.sign_that_decides_nothing_counts_nothing``). Or it may hold one part of the slot in
every case showing it: belief in that is the part's share times, case after case, how much
likelier the part made the answer than the slot's shares did (``NCA.held_case_multiplies``),
so a part that fails where it was proposed is all but ended and a lead is overcome
(``NCA.held_lead_overcome``). A sign's factor mixes the two by the chance that it holds
(``NCA.sign_factor_between``). Credit is shared without any hold, so that a hold is judged
by beliefs it has not itself shaped. A rival right in most cases loses its share only at
the rate at which it fails (``NCA.rival_shrinks_by_its_rate``), so no number of rounds
fixed beforehand is enough (``NCA.no_number_of_rounds_is_enough``); and one right in every
case is left where it was (``NCA.untold_apart_stays``), so that rounds which do not make
the answers held likelier say nothing. Rounds past the first are kept while the cases held
are foretold better for them (§82.23).

The ways proposed in a case are not believed each by itself. Those that share their leading
parts are one expert: it is believed by the product of those parts' beliefs, and that belief
is shared among its ways by their other parts, each of which is shared in turn among the
values its ways there give (§82.22, ``NCA.expert_shares_sum_to_its_belief``). So an expert
offered for every answer alike gives each an equal share, whatever the number of its ways
(``NCA.offered_for_every_answer_favours_none``), and is credited by the share it gave the
right one (``NCA.expert_credited_by_share_on_the_answer``). What a part that does not lead
foretold of a case is the belief on the right ways were the part sure, which its own belief
does not enter (``NCA.sure_part_share_free_of_its_belief``).

A kind of case needs no name: what its cases share is a sign. A whole reading with a table
of its own is a way of two parts, the second naming the first.

What a case, a sign, a part and a value are is the caller's.
"""

from __future__ import annotations

from array import array
from collections import defaultdict
from collections.abc import Callable, Hashable, Iterable
from typing import Any, Generic, TypeVar

from nca import native

X = TypeVar("X")
Part = tuple[Hashable, Hashable]
Way = tuple[Part, ...]
Expert = tuple[tuple[Part, ...], list[tuple[tuple[Part, int], ...]]]
_MOST_ASKED = 65536
"""How many parts that were only asked about are held at once."""


class Signed(Generic[X]):
    """Learns, from cases and their answers alone, which ways of answering go with which signs.

    ``propose(met)`` gives the ways of answering what was met, each with the value it gives;
    ``signs(met)`` gives the signs it shows. ``made(part)`` may give what a part is itself made
    of; such a part then starts from the shares of its pieces among all pieces credited, each
    drawn towards ``first(piece)`` (§82.15), and any other part starts equal to the others seen
    in its slot. ``hold`` is how many cases a start counts for; given several, the middle one is
    kept unless another clearly foretells answers set aside better (§82.20), judged on at most
    ``sample`` cases. ``rounds`` is how often credit is shared anew; where shares still move
    by more than ``settled`` it is shared further, at most ``most`` times in all, and a
    further round is kept only if the answers of the cases held are foretold better for it
    than for the round before, the first that is not ending the sharing (§82.23).
    ``prior`` is the chance,
    before any case, that a sign holds one part of a slot, or ``None`` for the share of signs
    found to hold one. ``unseen`` is what a part is left with by a case
    in which it was proposed and failed. ``under(part)`` may name a context a part is counted
    under: its belief is then its count among the right ways of that context over the
    context's count, whatever the belief in them (§82.21), and no sign bears on it.
    ``lead(part)`` may say which parts of a way name its expert (§82.22); without it every
    part does, and an expert is one way with the values it is offered for.
    """

    def __new__(cls, *arguments: Any, **options: Any) -> Any:
        if native.load("signs") is None:
            from nca.learning.references.signs import Signed as Reference
            return Reference(*arguments, **options)
        return super().__new__(cls)

    def __init__(self, propose: Callable[[X], Iterable[tuple[Way, Hashable]]], signs: Callable[[X], Iterable[Hashable]],
                 made: Callable[[Part], Iterable[Hashable]] | None = None,
                 first: Callable[[Hashable], float] = lambda piece: 0.5,
                 hold: float | Iterable[float] = (1.0, 2.0, 4.0, 8.0, 16.0), rounds: int = 8,
                 unseen: float = 1e-6, prior: float | None = 0.5, sample: int = 120,
                 under: Callable[[Part], Hashable | None] | None = None,
                 lead: Callable[[Part], bool] | None = None, settled: float = 1e-3, most: int = 200) -> None:
        self.propose, self.signs, self.made, self.first, self.under, self.lead = propose, signs, made, first, under, lead
        self.holds = (float(hold),) if isinstance(hold, int | float) else tuple(hold)
        self.rounds, self.unseen, self.sample, self.settled, self.most = rounds, unseen, sample, settled, most
        self._native = native.load("signs")
        try:
            self._learner = self._native.sign_learner(rounds, most, settled, unseen, 0.5 if prior is None else prior, prior is None,
                                                      sample, under is not None, array("d", self.holds))
        except self._native.SignError:
            raise ValueError("every hold, the sample, what is left unseen and the prior must be positive, the prior at most 1 "
                             "and the rounds not negative") from None
        self._parts: dict[Part, int] = {}
        self._pieces: dict[Hashable, int] = {}
        self._slots: dict[Hashable, int] = {}
        self._contexts: dict[Hashable, int] = {}
        self._signs: dict[Hashable, int] = {}
        self._learned = (0, 0, 0, 0)
        self._credit: dict[str, dict[Any, float]] = {}

    def _piece(self, piece: Hashable) -> int:
        if piece not in self._pieces:
            self._native.add_piece(self._learner, self.first(piece))
            self._pieces[piece] = len(self._pieces)
        return self._pieces[piece]

    def _part(self, part: Part) -> int:
        """The kernel's number for a part, which is asked for its context, its pieces and whether it leads when first met."""
        if part not in self._parts:
            context = None if self.under is None else self.under(part)
            slot = self._slots.get(part[0], len(self._slots))
            under = -1 if context is None else self._contexts.get(context, len(self._contexts))
            pieces = array("q", () if self.made is None else [self._piece(piece) for piece in self.made(part)])
            self._native.add_part(self._learner, slot, under, self.lead is None or bool(self.lead(part)), pieces)
            self._slots.setdefault(part[0], slot)
            if context is not None:
                self._contexts.setdefault(context, under)
            self._parts[part] = len(self._parts)
        return self._parts[part]

    def _sign(self, sign: Hashable) -> int:
        return self._signs.setdefault(sign, len(self._signs))

    def _shown(self, signs: Iterable[Hashable]) -> array[int]:
        """The kernel's numbers for signs, -1 for one that no case showed."""
        return array("q", [self._signs.get(sign, -1) for sign in signs])

    def _forget_names(self) -> None:
        """Forget the parts that were only asked about once these are many, so that long use takes no more memory."""
        if len(self._parts) > self._learned[0] + _MOST_ASKED:
            self._native.forget_parts(self._learner, *self._learned)
            for names, count in zip((self._parts, self._pieces, self._slots, self._contexts), self._learned, strict=True):
                while len(names) > count:
                    names.popitem()  # type: ignore[attr-defined]

    def _asked(self, proposed: Iterable[tuple[Way, Hashable]], shown: Iterable[Hashable]) -> Any:
        self._forget_names()
        return self._native.asked_signs(proposed, shown, self._parts, self._signs, self._part)

    def _slot(self, slot: Hashable) -> int:
        """The kernel's number for a slot, one that no part has for a slot never met."""
        return self._slots.get(slot, len(self._slots))

    @property
    def hold(self) -> float:
        """How many cases a start counts for."""
        return self._native.sign_hold(self._learner)

    @property
    def prior(self) -> float:
        """The chance, before any case, that a sign holds one part of a slot."""
        return self._native.sign_prior(self._learner)

    @property
    def chosen(self) -> int:
        """How many cases were held when the hold was last chosen."""
        return self._native.hold_chosen(self._learner)

    @property
    def kinds(self) -> dict[Hashable, set[Part]]:
        """The parts that were right in some case, by their slots."""
        kinds: dict[Hashable, set[Part]] = defaultdict(set)
        parts = list(self._parts)
        for part in self._native.right_parts(self._learner):
            kinds[parts[part][0]].add(parts[part])
        return kinds

    def _credited(self, kind: str, names: dict[Any, int], credit: Callable[[Any], Iterable[float]]) -> dict[Any, float]:
        """What has credit by name, and 0 for any other, read from the kernel once after every learning."""
        if kind not in self._credit:
            counted = zip(names, credit(self._learner))  # noqa: B905 - names given later have none
            self._credit[kind] = defaultdict(float, [one for one in counted if one[1]])
        return self._credit[kind]

    @property
    def part(self) -> dict[Part, float]:
        """The credit of each part."""
        return self._credited("part", self._parts, self._native.part_credit)

    @property
    def slot(self) -> dict[Hashable, float]:
        """The credit of all the parts of each slot."""
        return self._credited("slot", self._slots, self._native.slot_credit)

    @property
    def counted(self) -> dict[Part, float]:
        """In how many right ways of its context each part was."""
        return self._credited("counted", self._parts, self._native.counted_credit)

    @property
    def context(self) -> dict[Hashable, float]:
        """How many cases had right ways with parts in each context."""
        return self._credited("context", self._contexts, self._native.context_credit)

    def start(self, part: Part) -> float:
        """What a part is believed before any credit: the product of its pieces' shares, or
        an equal share with the parts seen in its slot and one not yet seen."""
        return self._native.part_start(self._learner, self._part(part))

    def share(self, part: Part) -> float:
        """A part's belief by its credit alone, whatever the signs."""
        return self._native.part_share(self._learner, self._part(part))

    def room(self, slot: Hashable) -> float:
        """The shares of a slot's parts and of one not yet seen, summed."""
        return self._native.slot_room(self._learner, self._slot(slot))

    def decides(self, slot: Hashable, sign: Hashable) -> float:
        """How much a sign settles a slot: one less the spread of the slot's parts over the
        cases showing the sign, as a share of the greatest spread there could be, and less
        while few such cases were met."""
        return self._native.sign_decides(self._learner, self._slot(slot), self._signs.get(sign, -1))

    def leans(self, part: Part, sign: Hashable) -> float:
        """The factor of a sign that only leans (§82.16), raised to what it decides (§82.17)."""
        return self._native.sign_leans(self._learner, self._part(part), self._signs.get(sign, -1))

    def foretold(self, part: Part, sign: Hashable) -> float:
        """The log of how much likelier a part made the answers of the cases showing a sign
        than the slot's shares did; a case in which it was proposed and gave nothing all but
        ends it, one in which it was not proposed says nothing."""
        return self._native.sign_foretold(self._learner, self._part(part), self._signs.get(sign, -1))

    def holds_at(self, slot: Hashable, sign: Hashable) -> float:
        """The chance that a sign holds one part of a slot in every case showing it."""
        return self._native.sign_holds(self._learner, self._slot(slot), self._signs.get(sign, -1))

    def factor(self, part: Part, sign: Hashable) -> float:
        """A sign's factor for a part: by the chance that the sign holds a part of the slot,
        the held belief over the share; by the rest, the factor of a sign that leans (§82.19).
        A part whose share is too small to be written is held by no sign."""
        return self._native.sign_factor(self._learner, self._part(part), self._signs.get(sign, -1))

    def beliefs(self, parts: Iterable[Part], shown: Iterable[Hashable]) -> dict[Part, float]:
        """The belief in each of the parts in a case showing these signs, not made to sum to one."""
        self._forget_names()
        asked = list(parts)
        return dict(zip(asked, self._native.part_beliefs(self._learner, array("q", map(self._part, asked)), self._shown(shown)), strict=True))

    def table(self, shown: Iterable[Hashable]) -> dict[Part, float]:
        """The belief in every part seen, in a case showing these signs, summing to one within
        a slot together with what is left for a part not yet seen."""
        parts = list(self._parts)
        return {parts[part]: belief for part, belief in zip(
            self._native.right_parts(self._learner), self._native.slot_beliefs(self._learner, self._shown(shown)), strict=True)}

    def offered(self, proposed: Iterable[tuple[Way, Hashable]], shown: Iterable[Hashable]) -> list[float]:
        """The belief in each way proposed in a case showing these signs: its expert's belief times the way's
        share of the expert (§82.22), nought for a way that gives no value."""
        return list(self._native.way_beliefs(self._learner, self._asked(proposed, shown)))

    def learn(self, cases: Iterable[tuple[X, Hashable]]) -> int:
        """Add cases (what was met, the right value), share every case's credit anew among
        the ways that gave its value, and judge anew what each sign holds. Gives how many of
        the new cases some way reached."""
        proposed = self._native.proposed_signs(list(cases), self.propose, self.signs, self._parts, self._signs, self._part, self._sign)
        self._credit = {}
        reached = self._native.learn_signs(self._learner, proposed)
        self._learned = (len(self._parts), len(self._pieces), len(self._slots), len(self._contexts))
        return reached

    def settle(self) -> int:
        """Share credit anew ``rounds`` times; then, where shares still move, look further
        (§82.23): a round is kept if the answers of the cases held are foretold better for it
        than for the round before, and the looking ends at the first round that is not kept,
        or at ``most`` rounds. Gives the rounds shared, kept or not."""
        self._credit = {}
        return self._native.settle_signs(self._learner)

    def fit(self) -> float:
        """How well the answers of the cases held are foretold: the mean, over at most
        ``sample`` of the cases some way reached, of the log of the share of belief that lies,
        among all the ways proposed there, on those that gave the answer."""
        return self._native.answers_foretold(self._learner)

    def says(self, met: X) -> Hashable | None:
        """The value with the most belief behind it among the ways proposed, or ``None``
        where none is proposed."""
        proposed = tuple(self.propose(met))
        best = self._native.say_signs(self._learner, self._asked(proposed, self.signs(met)))
        return proposed[best][1] if best >= 0 else None

    def believed(self, way: Way, table: dict[Part, float]) -> float:
        """The belief in a way by itself under a table: the product of its parts' beliefs."""
        belief = 1.0
        for part in way:
            belief *= table.get(part, self.unseen)
        return belief

    def gathered(self, proposed: Iterable[tuple[Way, Hashable]]) -> tuple[list[Expert], list[tuple[int, int] | None]]:
        """The experts of the ways proposed in a case (§82.22) and, for each way, its expert
        and its place there; ``None`` for a way that gives no value. An expert is the ways
        that share their leading parts: those parts, and for each of its ways the other
        parts, each with how many different values the expert's ways holding it give."""
        index: dict[tuple[Part, ...], int] = {}
        rests: list[list[tuple[Part, ...]]] = []
        given: list[dict[Part, set[Hashable]]] = []
        places: list[tuple[int, int] | None] = []
        for way, value in proposed:
            if value is None:
                places.append(None)
                continue
            first = tuple(way) if self.lead is None else tuple(part for part in way if self.lead(part))
            rest = () if self.lead is None else tuple(part for part in way if not self.lead(part))
            at = index.setdefault(first, len(index))
            if at == len(rests):
                rests.append([])
                given.append(defaultdict(set))
            for part in rest:
                given[at][part].add(value)
            places.append((at, len(rests[at])))
            rests[at].append(rest)
        experts = [(first, [tuple((part, len(given[at][part])) for part in rest) for rest in rests[at]]) for first, at in index.items()]
        return experts, places

    def weighed(self, experts: list[Expert], places: Iterable[tuple[int, int] | None], table: dict[Part, float]) -> list[float]:
        """The belief in each way placed: its expert's belief, the product of its leading
        parts' beliefs, times the way's share of the expert; nought for a way not placed."""
        scale: list[float] = []
        shares: list[list[float]] = []
        for first, rests in experts:
            each = []
            for rest in rests:
                share = 1.0
                for part, among in rest:
                    share *= table.get(part, self.unseen) / among
                each.append(share)
            whole = sum(each)
            belief = 1.0
            for part in first:
                belief *= table.get(part, self.unseen)
            shares.append(each)
            scale.append(belief / whole if whole > 0 else 0.0)
        return [0.0 if place is None else scale[place[0]] * shares[place[0]][place[1]] for place in places]

    def sure(self, experts: list[Expert], places: Iterable[tuple[int, int]], table: dict[Part, float]) -> list[dict[Part, float]]:
        """For each way placed and each of its parts that does not lead, the belief that would
        lie on the way were that part sure (§82.22): its expert's belief, shared among the
        expert's ways holding the part by their other parts. The part's own belief does not
        enter (``NCA.sure_part_share_free_of_its_belief``)."""
        found: dict[tuple[int, Part], tuple[float, dict[int, float]]] = {}
        out: list[dict[Part, float]] = []
        for at, way in places:
            first, rests = experts[at]
            mine: dict[Part, float] = {}
            for part, _ in rests[way]:
                if (at, part) not in found:
                    belief = 1.0
                    for one in first:
                        belief *= table.get(one, self.unseen)
                    shares: dict[int, float] = {}
                    for other, rest in enumerate(rests):
                        if any(one == part for one, _ in rest):
                            share = 1.0
                            for one, among in rest:
                                share *= (1.0 if one == part else table.get(one, self.unseen)) / among
                            shares[other] = share
                    whole = sum(shares.values())
                    found[at, part] = (belief / whole if whole > 0 else 0.0, shares)
                scale, shares = found[at, part]
                mine[part] = scale * shares[way]
            out.append(mine)
        return out
