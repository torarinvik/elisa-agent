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

from collections import defaultdict
from collections.abc import Callable, Hashable, Iterable
from math import exp, log
from typing import Generic, TypeVar

X = TypeVar("X")
Part = tuple[Hashable, Hashable]
Way = tuple[Part, ...]
Leave = tuple[dict[Part, float], dict[tuple[Hashable, Hashable], float]]
Expert = tuple[tuple[Part, ...], list[tuple[tuple[Part, int], ...]]]
Spread = tuple[list[Expert], list[tuple[int, int]]]
Record = tuple[frozenset[Hashable], list[Way], frozenset[Part], Spread]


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

    def __init__(self, propose: Callable[[X], Iterable[tuple[Way, Hashable]]], signs: Callable[[X], Iterable[Hashable]],
                 made: Callable[[Part], Iterable[Hashable]] | None = None,
                 first: Callable[[Hashable], float] = lambda piece: 0.5,
                 hold: float | Iterable[float] = (1.0, 2.0, 4.0, 8.0, 16.0), rounds: int = 8,
                 unseen: float = 1e-6, prior: float | None = 0.5, sample: int = 120,
                 under: Callable[[Part], Hashable | None] | None = None,
                 lead: Callable[[Part], bool] | None = None, settled: float = 1e-3, most: int = 200) -> None:
        self.propose, self.signs, self.made, self.first, self.under, self.lead = propose, signs, made, first, under, lead
        self.holds = (float(hold),) if isinstance(hold, (int, float)) else tuple(hold)
        self.hold, self.rounds = self.holds[len(self.holds) // 2], rounds
        self.unseen, self.given, self.sample, self.chosen, self.settled, self.most = unseen, prior, sample, 0, settled, most
        self.prior = 0.5 if prior is None else prior
        self.records: list[Record] = []
        self.proposed: list[tuple[list[Expert], list[tuple[int, int] | None], list[int], list[Way]]] = []
        self.cases: list[tuple[frozenset[Hashable], list[Way]]] = []
        self.kinds: dict[Hashable, set[Part]] = defaultdict(set)
        self.part: dict[Part, float] = defaultdict(float)
        self.slot: dict[Hashable, float] = defaultdict(float)
        self.shown: dict[tuple[Part, Hashable], float] = defaultdict(float)
        self.sign: dict[Hashable, int] = defaultdict(int)
        self.piece: dict[Hashable, float] = defaultdict(float)
        self.pieces = 0.0
        self.offered: dict[tuple[Part, Hashable], int] = defaultdict(int)
        self.gave: dict[tuple[Part, Hashable], int] = defaultdict(int)
        self.logs: dict[tuple[Hashable, Hashable], dict[Part, float]] = defaultdict(dict)
        self.own: list[dict[Part, float]] = []
        self.counted: dict[Part, float] = defaultdict(float)
        self.context: dict[Hashable, float] = defaultdict(float)
        self.within: list[dict[Part, float]] = []
        self.spread: list[Spread] = []
        self._known: dict[Part, Part] = {}
        self._started: dict[Part, float] = {}
        self._decides: dict[tuple[Hashable, Hashable], float] | None = None
        self._room: dict[Hashable, float] = {}
        self._held: dict[tuple[Hashable, Hashable], tuple[float, float, dict[Part, float]]] = {}
        self._factor: dict[tuple[Part, Hashable], float] = {}

    def start(self, part: Part) -> float:
        """What a part is believed before any credit: the product of its pieces' shares, or
        an equal share with the parts seen in its slot and one not yet seen."""
        if part not in self._started:
            found = None if self.made is None else list(self.made(part))
            if not found:
                self._started[part] = 1.0 / (len(self.kinds[part[0]]) + 1)
            else:
                belief = 1.0
                for piece in found:
                    belief *= (self.piece[piece] + self.hold * self.first(piece)) / (self.pieces + self.hold)
                self._started[part] = belief
        return self._started[part]

    def share(self, part: Part) -> float:
        """A part's belief by its credit alone, whatever the signs."""
        return (self.part[part] + self.hold * self.start(part)) / (self.slot[part[0]] + self.hold)

    def room(self, slot: Hashable) -> float:
        """The shares of a slot's parts and of one not yet seen, summed."""
        if slot not in self._room:
            kinds = self.kinds[slot]
            unmet = self.hold / ((len(kinds) + 1) * (self.slot[slot] + self.hold))
            self._room[slot] = sum(self.share(part) for part in kinds) + unmet
        return self._room[slot]

    def decides(self, slot: Hashable, sign: Hashable) -> float:
        """How much a sign settles a slot: one less the spread of the slot's parts over the
        cases showing the sign, as a share of the greatest spread there could be, and less
        while few such cases were met."""
        if self._decides is None:
            place = {part: at for kinds in self.kinds.values() for at, part in enumerate(kinds)}
            found: dict[tuple[Hashable, Hashable], list[tuple[int, float]]] = defaultdict(list)
            for (part, seen), share in self.shown.items():
                if share != 0 and part in place:
                    found[part[0], seen].append((place[part], share))
            self._decides = {}
            for (one, seen), held in found.items():
                held.sort()
                total = sum(share for _, share in held)
                if total > 0 and len(self.kinds[one]) >= 2:
                    spread = -sum(share / total * log(share / total) for _, share in held if share / total > 0) / log(len(self.kinds[one]))
                    self._decides[one, seen] = max(0.0, 1.0 - spread) * total / (total + self.hold)
        return self._decides.get((slot, sign), 0.0)

    def leans(self, part: Part, sign: Hashable) -> float:
        """The factor of a sign that only leans (§82.16), raised to what it decides (§82.17)."""
        weight = self.decides(part[0], sign)
        if weight <= 0:
            return 1.0
        often = self.sign[sign] / len(self.cases)
        return ((self.shown[part, sign] + self.hold * often) / ((self.part[part] + self.hold) * often)) ** weight

    def foretold(self, part: Part, sign: Hashable) -> float:
        """The log of how much likelier a part made the answers of the cases showing a sign
        than the slot's shares did; a case in which it was proposed and gave nothing all but
        ends it, one in which it was not proposed says nothing."""
        failed = self.offered[part, sign] - self.gave[part, sign]
        return self.logs[part[0], sign].get(part, 0.0) + failed * log(self.unseen)

    def held(self, slot: Hashable, sign: Hashable) -> tuple[float, float, dict[Part, float]]:
        """For a slot and a sign: the greatest log among the slot's parts, each part's share
        times what it foretold (over that greatest), and the sum of those."""
        key = (slot, sign)
        if key not in self._held:
            logs = {part: self.foretold(part, sign) for part in self.logs[key]}
            top = max(logs.values(), default=0.0)
            terms = {part: self.share(part) / self.room(slot) * exp(max(-700.0, at - top)) for part, at in logs.items()}
            self._held[key] = (top, sum(terms.values()), terms)
        return self._held[key]

    def holds_at(self, slot: Hashable, sign: Hashable) -> float:
        """The chance that a sign holds one part of a slot in every case showing it."""
        top, whole, terms = self.held(slot, sign)
        if not terms or whole <= 0:
            return self.prior
        return 1.0 / (1.0 + (1 - self.prior) / self.prior * exp(max(-700.0, min(700.0, -top))) / whole)

    def factor(self, part: Part, sign: Hashable, leave: Leave | None = None) -> float:
        """A sign's factor for a part: by the chance that the sign holds a part of the slot,
        the held belief over the share; by the rest, the factor of a sign that leans (§82.19).
        A part whose share is too small to be written is held by no sign. ``leave`` takes
        one case's own say out of what its signs hold."""
        if leave is None and (part, sign) in self._factor:
            return self._factor[part, sign]
        leans = self.leans(part, sign)
        top, whole, terms = self.held(part[0], sign)
        share = self.share(part) / self.room(part[0])
        mine = terms.get(part)
        if mine is None:
            mine = share * exp(max(-700.0, min(700.0, self.foretold(part, sign) - top))) if self.offered[part, sign] else 0.0
        met = self.sign[sign]
        if leave is not None:
            met -= 1
            whole -= leave[1].get((part[0], sign), 0.0)
            if part in leave[0] and part in terms:
                mine -= terms[part] * (1 - exp(max(-700.0, -leave[0][part])))
        if met < 1 or whole <= 0 or not terms:
            out = (1 - self.prior) * leans + self.prior
        else:
            chance = 1.0 / (1.0 + (1 - self.prior) / self.prior * exp(max(-700.0, min(700.0, -top))) / whole)
            room = share * whole
            out = (1 - chance) * leans + (chance * max(mine, 0.0) / room if room > 0 else 0.0)
        if leave is None:
            self._factor[part, sign] = out
        return out

    def beliefs(self, parts: Iterable[Part], shown: Iterable[Hashable], own: dict[Part, float] | None = None,
                holding: bool = True, within: dict[Part, float] | None = None) -> dict[Part, float]:
        """The belief in each of the parts in a case showing these signs, not made to sum to
        one. ``own`` is what the case itself said for its parts, to be left out; without
        ``holding`` signs only lean."""
        shown = [sign for sign in shown if self.sign[sign] > 0]
        leave: Leave | None = None
        if own is not None and holding:
            less: dict[tuple[Hashable, Hashable], float] = defaultdict(float)
            for part, was in own.items():
                for sign in shown:
                    terms = self.held(part[0], sign)[2]
                    if part in terms:
                        less[part[0], sign] += terms[part] * (1 - exp(max(-700.0, -was)))
            leave = (own, less)
        out = {}
        for part in parts:
            context = None if self.under is None else self.under(part)
            if context is not None:
                mine = 0.0 if within is None else within.get(part, 0.0)
                out[part] = (self.counted[part] - mine + self.hold * self.start(part)) / (self.context[context] - mine + self.hold)
                continue
            belief = self.share(part)
            for sign in shown:
                belief *= self.factor(part, sign, leave) if holding else self.leans(part, sign)
            out[part] = belief
        return out

    def table(self, shown: Iterable[Hashable]) -> dict[Part, float]:
        """The belief in every part seen, in a case showing these signs, summing to one within
        a slot together with what is left for a part not yet seen."""
        shown, out = list(shown), {}
        for slot, kinds in self.kinds.items():
            raw = self.beliefs(kinds, shown)
            total = sum(raw.values()) + self.hold / ((len(kinds) + 1) * (self.slot[slot] + self.hold))
            for part, belief in raw.items():
                out[part] = belief / total
        return out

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

    def learn(self, cases: Iterable[tuple[X, Hashable]]) -> int:
        """Add cases (what was met, the right value), share every case's credit anew among
        the ways that gave its value, and judge anew what each sign holds. Gives how many of
        the new cases some way reached."""
        reached = 0
        for met, value in cases:
            proposed = list(self.propose(met))
            mine = [at for at, (_, given) in enumerate(proposed) if given == value and given is not None]
            spread: Spread = ([], [])
            if mine:
                proposed = [(tuple(self._known.setdefault(part, part) for part in way), given) for way, given in proposed]
                experts, places = self.gathered(proposed)
                kept = {old: new for new, old in enumerate(sorted({places[at][0] for at in mine}))}  # type: ignore[index]
                spread = ([experts[old] for old in kept], [(kept[places[at][0]], places[at][1]) for at in mine])  # type: ignore[index]
            right = [proposed[at][0] for at in mine]
            offered = frozenset(part for way, _ in proposed for part in way) if right else frozenset()
            record = (frozenset(self.signs(met)), right, offered, spread)
            self.records.append(record)
            self.proposed.append((experts, places, mine, [way for way, given in proposed if given is None]) if mine else ([], [], [], []))
            self._add(record)
            reached += bool(right)
        if len(self.holds) > 1 and len(self.records) >= 8 and len(self.records) >= 1.3 * self.chosen:
            self._choose()
        self.settle()
        return reached

    def settle(self) -> int:
        """Share credit anew ``rounds`` times; then, where shares still move, look further
        (§82.23): a round is kept if the answers of the cases held are foretold better for it
        than for the round before, and the looking ends at the first round that is not kept,
        or at ``most`` rounds. Gives the rounds shared, kept or not."""
        moved = 0.0
        for _ in range(self.rounds):
            moved = self._round()
        done = self.rounds
        if moved <= self.settled or done >= self.most:
            return done
        best, kept = self.fit(), self._state()
        while done < self.most and moved > self.settled:
            moved = self._round()
            done += 1
            told = self.fit()
            if told <= best:
                break
            best, kept = told, self._state()
        (self.part, self.slot, self.shown, self.logs, self.own, self.counted, self.context, self.within, self.piece, self.pieces,
         self.prior) = kept
        self._started, self._decides, self._room, self._held, self._factor = {}, None, {}, {}, {}
        return done

    def _state(self) -> tuple[object, ...]:
        """What a round leaves behind; a round builds these anew and changes none in place."""
        return (self.part, self.slot, self.shown, self.logs, self.own, self.counted, self.context, self.within, self.piece, self.pieces,
                self.prior)

    def fit(self) -> float:
        """How well the answers of the cases held are foretold: the mean, over at most
        ``sample`` of the cases some way reached, of the log of the share of belief that lies,
        among all the ways proposed there, on those that gave the answer."""
        reached = [at for at, record in enumerate(self.records) if record[1]]
        drawn = reached[::max(1, len(reached) // self.sample)][:self.sample]
        total = 0.0
        for at in drawn:
            experts, places, right, silent = self.proposed[at]
            parts = {part for first, rests in experts for part in (*first, *(one for rest in rests for one, _ in rest))}
            table = self.beliefs(parts.union(*silent), self.records[at][0])
            weights = self.weighed(experts, places, table)
            behind = sum(weights) + sum(self.believed(way, table) for way in silent)
            total += log(max(sum(weights[one] for one in right) / behind, self.unseen)) if behind > 0 else log(self.unseen)
        return total / len(drawn) if drawn else 0.0

    def _add(self, record: Record) -> None:
        signs, right, offered, spread = record
        for sign in signs:
            self.sign[sign] += 1
        for part in {part for way in right for part in way}:
            self.kinds[part[0]].add(part)
            if self.under is None or self.under(part) is None:
                for sign in signs:
                    self.gave[part, sign] += 1
        for part in offered:
            if self.under is None or self.under(part) is None:
                for sign in signs:
                    self.offered[part, sign] += 1
        self.cases.append((signs, right))
        self.own.append({})
        self.within.append({})
        self.spread.append(spread)

    def foretells(self, record: Record) -> float:
        """The log of the belief that lay on the ways giving a case's answer, the beliefs of
        each slot summing to one."""
        experts, places = record[3]
        return log(max(sum(self.weighed(experts, places, self.table(record[0]))), self.unseen))

    def _choose(self) -> None:
        """Keep the middle hold unless under another the answers of cases set aside, each
        quarter of a sample in turn, were foretold better by more than one standard error
        of the differences case by case (§82.20)."""
        step = max(1, len(self.records) // self.sample)
        drawn = self.records[::step][:self.sample]
        scores: dict[float, list[float]] = {hold: [] for hold in self.holds}
        for fold in range(4):
            aside = drawn[fold::4]
            for hold in self.holds:
                pupil: Signed[X] = Signed(self.propose, self.signs, self.made, self.first, hold, self.rounds, self.unseen, self.given,
                                          lead=self.lead, most=self.rounds)
                for at, record in enumerate(drawn):
                    if at % 4 != fold:
                        pupil._add(record)
                pupil.settle()
                scores[hold].extend(pupil.foretells(record) for record in aside)
        middle = self.holds[len(self.holds) // 2]
        self.hold, most = middle, 0.0
        for hold in self.holds:
            apart = [mine - kept for mine, kept in zip(scores[hold], scores[middle], strict=True)]
            mean = sum(apart) / len(apart)
            error = (sum((one - mean) ** 2 for one in apart) / (len(apart) - 1) / len(apart)) ** 0.5
            if mean - error > most:
                self.hold, most = hold, mean - error
        self.chosen = len(self.records)
        self._started, self._decides, self._room, self._held, self._factor = {}, None, {}, {}, {}

    def _round(self) -> float:
        """Share every case's credit once more; gives the most that any part's share of its
        slot's credit moved."""
        part: dict[Part, float] = defaultdict(float)
        slot: dict[Hashable, float] = defaultdict(float)
        shown: dict[tuple[Part, Hashable], float] = defaultdict(float)
        logs: dict[tuple[Hashable, Hashable], dict[Part, float]] = defaultdict(dict)
        counted: dict[Part, float] = defaultdict(float)
        contexts: dict[Hashable, float] = defaultdict(float)
        own: list[dict[Part, float]] = []
        within: list[dict[Part, float]] = []
        for (signs, right), was, inside, (experts, places) in zip(self.cases, self.own, self.within, self.spread, strict=True):
            parts = {one for way in right for one in way}
            parts.update(one for _, rests in experts for rest in rests for one, _ in rest)
            plain = self.beliefs(parts, signs, holding=False, within=inside)
            credit = self.weighed(experts, places, plain)
            whole = sum(credit)
            if whole <= 0:
                own.append({})
                within.append({})
                continue
            table = self.beliefs(parts, signs, was, within=inside)
            likely: dict[Part, float] = defaultdict(float)
            for way, given, behind, sure in zip(right, credit, self.weighed(experts, places, table), self.sure(experts, places, table), strict=True):
                for one in way:
                    part[one] += given / whole
                    slot[one[0]] += given / whole
                    for seen in signs:
                        shown[one, seen] += given / whole
                    if one in sure:
                        likely[one] += sure[one]
                    elif table[one] > 0:
                        likely[one] += behind / table[one]
            mine: dict[Part, float] = {}
            if self.under is not None:
                among: dict[Hashable, float] = defaultdict(float)
                for way, given in zip(right, credit, strict=True):
                    for one in way:
                        context = self.under(one)
                        if context is not None:
                            among[context] += given
                for way, given in zip(right, credit, strict=True):
                    for one in way:
                        context = self.under(one)
                        if context is not None and among[context] > 0:
                            mine[one] = mine.get(one, 0.0) + given / among[context]
                for one, share in mine.items():
                    counted[one] += share
                    contexts[self.under(one)] += share
            within.append(mine)
            under: dict[Hashable, float] = defaultdict(float)
            for one, chance in likely.items():
                if one not in mine:
                    under[one[0]] += self.share(one) / self.room(one[0]) * chance
            said = {one: log(max(chance / under[one[0]], self.unseen)) for one, chance in likely.items()
                    if one not in mine and under[one[0]] > 0}
            own.append(said)
            for one, at in said.items():
                for seen in signs:
                    logs[one[0], seen][one] = logs[one[0], seen].get(one, 0.0) + at
        moved = max((abs(given - self.part.get(one, 0.0)) / (slot[one[0]] + self.hold) for one, given in part.items()), default=0.0)
        moved = max(moved, max((given / (self.slot[one[0]] + self.hold) for one, given in self.part.items() if one not in part), default=0.0))
        self.part, self.slot, self.shown, self.logs, self.own = part, slot, shown, logs, own
        self.counted, self.context, self.within = counted, contexts, within
        self.piece, self.pieces = defaultdict(float), 0.0
        self._started, self._decides, self._room, self._held, self._factor = {}, None, {}, {}, {}
        if self.made is not None:
            for one, given in part.items():
                for piece in self.made(one):
                    self.piece[piece] += given
                    self.pieces += given
        if self.given is None:
            chances = [self.holds_at(slot, sign) for (slot, sign), found in self.logs.items() if found]
            self.prior = (sum(chances) + 1) / (len(chances) + 2)
            self._held, self._factor = {}, {}
        return moved

    def says(self, met: X) -> Hashable | None:
        """The value with the most belief behind it among the ways proposed, or ``None``
        where none is proposed."""
        proposed = list(self.propose(met))
        table = self.beliefs({part for way, _ in proposed for part in way}, self.signs(met))
        experts, places = self.gathered(proposed)
        behind: dict[Hashable, float] = defaultdict(float)
        for (way, value), belief in zip(proposed, self.weighed(experts, places, table), strict=True):
            behind[value] += self.believed(way, table) if value is None else belief
        return max(behind, key=lambda value: (behind[value], repr(value))) if behind else None
