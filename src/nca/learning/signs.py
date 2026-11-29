"""Ways of answering believed by the signs a case shows (THEORY §82.16, §82.17).

A case is something met and the answer the world gave. The caller proposes, for what was
met, ways of answering with the value each gives; a way is a tuple of parts, each a
``(slot, kind)``. The ways that gave a case's answer share one unit of credit, each by
its belief (§82.9), and pass it to their parts (§82.15).

A part's belief is not one number for all cases. A case shows signs, and for every sign
the credit of each part in the cases showing it is kept. In a case a part is believed by
its share in its slot times, for each sign shown, how much oftener the sign stands with
the part than at all (``NCA.sign_apart_leaves_belief``), and the beliefs of a slot's parts
are made to sum to one. A sign counts in a slot by how much it decides there: one less the
spread of the slot's parts over the cases showing it, as the power its factor is raised
to (``NCA.sign_that_decides_nothing_counts_nothing``). So which signs to look at, slot by
slot, is learned and not given.

What a case, a sign, a part and a value are is the caller's.
"""

from collections import defaultdict
from collections.abc import Callable, Hashable, Iterable
from math import log
from typing import Generic, TypeVar

X = TypeVar("X")
Part = tuple[Hashable, Hashable]
Way = tuple[Part, ...]


class Signed(Generic[X]):
    """Learns, from cases and their answers alone, which ways of answering go with which signs.

    ``propose(met)`` gives the ways of answering what was met, each with the value it gives;
    ``signs(met)`` gives the signs it shows. ``made(part)`` may give what a part is itself made
    of; such a part then starts from the shares of its pieces among all pieces credited, each
    drawn towards ``first(piece)`` (§82.15), and any other part starts equal to the others seen
    in its slot. ``hold`` is how many cases a start counts for, ``rounds`` how often credit is
    shared anew.
    """

    def __init__(self, propose: Callable[[X], Iterable[tuple[Way, Hashable]]], signs: Callable[[X], Iterable[Hashable]],
                 made: Callable[[Part], Iterable[Hashable]] | None = None,
                 first: Callable[[Hashable], float] = lambda piece: 0.5, hold: float = 5.0, rounds: int = 8,
                 unseen: float = 1e-6) -> None:
        self.propose, self.signs, self.made, self.first = propose, signs, made, first
        self.hold, self.rounds, self.unseen = hold, rounds, unseen
        self.cases: list[tuple[frozenset[Hashable], list[Way]]] = []
        self.kinds: dict[Hashable, set[Part]] = defaultdict(set)
        self.part: dict[Part, float] = defaultdict(float)
        self.slot: dict[Hashable, float] = defaultdict(float)
        self.shown: dict[tuple[Part, Hashable], float] = defaultdict(float)
        self.sign: dict[Hashable, float] = defaultdict(float)
        self.piece: dict[Hashable, float] = defaultdict(float)
        self.pieces = 0.0
        self._started: dict[Part, float] = {}
        self._decides: dict[tuple[Hashable, Hashable], float] = {}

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

    def decides(self, slot: Hashable, sign: Hashable) -> float:
        """How much a sign settles a slot: one less the spread of the slot's parts over the
        cases showing the sign, as a share of the greatest spread there could be, and less
        while few such cases were met."""
        key = (slot, sign)
        if key not in self._decides:
            held = [self.shown[part, sign] for part in self.kinds[slot]]
            total = sum(held)
            if total <= 0 or len(held) < 2:
                self._decides[key] = 0.0
            else:
                spread = -sum(share / total * log(share / total) for share in held if share > 0) / log(len(held))
                self._decides[key] = max(0.0, 1.0 - spread) * total / (total + self.hold)
        return self._decides[key]

    def table(self, shown: Iterable[Hashable]) -> dict[Part, float]:
        """The belief in every part in a case showing these signs, summing to one within a
        slot together with what is left for a part not yet seen."""
        shown, out = [sign for sign in shown if self.sign[sign] > 0], {}
        for slot, kinds in self.kinds.items():
            raw: dict[Part, float] = {}
            for part in kinds:
                belief = (self.part[part] + self.hold * self.start(part)) / (self.slot[slot] + self.hold)
                for sign in shown:
                    weight = self.decides(slot, sign)
                    if weight > 0:
                        often = self.sign[sign] / len(self.cases)
                        belief *= ((self.shown[part, sign] + self.hold * often) / ((self.part[part] + self.hold) * often)) ** weight
                raw[part] = belief
            total = sum(raw.values()) + self.hold / ((len(kinds) + 1) * (self.slot[slot] + self.hold))
            for part, belief in raw.items():
                out[part] = belief / total
        return out

    def believed(self, way: Way, table: dict[Part, float]) -> float:
        """The belief in a way under a table: the product of its parts' beliefs."""
        belief = 1.0
        for part in way:
            belief *= table.get(part, self.unseen)
        return belief

    def learn(self, cases: Iterable[tuple[X, Hashable]]) -> int:
        """Add cases (what was met, the right value) and share every case's credit anew
        among the ways that gave its value. Gives how many of the new cases some way reached."""
        reached = 0
        for met, value in cases:
            right = [way for way, given in self.propose(met) if given == value]
            reached += bool(right)
            for way in right:
                for part in way:
                    self.kinds[part[0]].add(part)
            self.cases.append((frozenset(self.signs(met)), right))
        for _ in range(self.rounds):
            part: dict[Part, float] = defaultdict(float)
            slot: dict[Hashable, float] = defaultdict(float)
            shown: dict[tuple[Part, Hashable], float] = defaultdict(float)
            sign: dict[Hashable, float] = defaultdict(float)
            for signs, right in self.cases:
                for one in signs:
                    sign[one] += 1
                if not right:
                    continue
                table = self.table(signs)
                held = [self.believed(way, table) for way in right]
                if sum(held) <= 0:
                    continue
                for way, belief in zip(right, held, strict=True):
                    share = belief / sum(held)
                    for one in way:
                        part[one] += share
                        slot[one[0]] += share
                        for seen in signs:
                            shown[one, seen] += share
            self.part, self.slot, self.shown, self.sign = part, slot, shown, sign
            self.piece, self.pieces, self._started, self._decides = defaultdict(float), 0.0, {}, {}
            if self.made is not None:
                for one, share in part.items():
                    for piece in self.made(one):
                        self.piece[piece] += share
                        self.pieces += share
        return reached

    def says(self, met: X) -> Hashable | None:
        """The value with the most belief behind it among the ways proposed, or ``None``
        where none is proposed."""
        table = self.table(self.signs(met))
        behind: dict[Hashable, float] = defaultdict(float)
        for way, value in self.propose(met):
            behind[value] += self.believed(way, table)
        return max(behind, key=lambda value: (behind[value], repr(value))) if behind else None
