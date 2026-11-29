"""Readings held to every case of their kind (THEORY §82.18).

Cases come in kinds, named by the caller. For what was met the caller proposes readings and,
under each, parts with the value each gives. One reading is taken to hold for all cases of a
kind, so belief in a reading there is its start times, case after case, the share of its
parts' belief that lay on the answer given (``NCA.held_case_multiplies``). A part's count is
kept under its reading and comes from the cases before, so a reading is judged by how well
it, with what it had learned, foretold the answers. A reading that foretells worse than
another falls behind it by a factor every case, whatever its start
(``NCA.held_lead_overcome``).

``made`` may give what a reading or a part is made of. Pieces are credited case by case by
the belief in the reading, and a kind starts from what the other kinds credited, never from
its own cases. How many cases a start counts for is fitted: of the holds given, the one
under which the answers met were likeliest.

What a case, a kind, a reading, a part and a value are is the caller's.
"""

from collections import defaultdict
from collections.abc import Callable, Hashable, Iterable
from math import exp, log
from typing import Generic, TypeVar

X = TypeVar("X")
Offer = dict[Hashable, list[tuple[Hashable, Hashable]]]
Counts = dict[Hashable, dict[Hashable, float]]
Fit = tuple[float, dict[Hashable, float], Counts, dict[Hashable, float]]


class Held(Generic[X]):
    """Learns, from cases and their answers alone, which reading holds in each kind of case.

    ``propose(met)`` gives ``(reading, part, value)``: under the reading, the part gives the
    value. ``made(thing)`` may give the pieces of a reading or a part, each first worth
    ``first(piece)``. ``hold`` is how many cases a start counts for, or several to choose
    among; ``rounds`` is how often the kinds are fitted anew to what the others credited.
    """

    def __init__(self, propose: Callable[[X], Iterable[tuple[Hashable, Hashable, Hashable]]],
                 made: Callable[[Hashable], Iterable[Hashable]] | None = None,
                 first: Callable[[Hashable], float] = lambda piece: 0.5,
                 hold: float | Iterable[float] = (0.1, 0.3, 1.0, 3.0, 10.0, 30.0), rounds: int = 3,
                 unseen: float = 1e-6) -> None:
        self.propose, self.made, self.first, self.rounds, self.unseen = propose, made, first, rounds, unseen
        self.holds = (float(hold),) if isinstance(hold, (int, float)) else tuple(hold)
        self.hold = self.holds[len(self.holds) // 2]
        self.kinds: dict[Hashable, list[tuple[Offer, Hashable]]] = defaultdict(list)
        self.credit: dict[Hashable, dict[Hashable, float]] = {}
        self.fitted: dict[Hashable, tuple[dict[Hashable, float], Counts]] = {}

    def offer(self, met: X) -> Offer:
        """The parts proposed under each reading, with the value each gives."""
        out: Offer = defaultdict(list)
        for reading, part, value in self.propose(met):
            out[reading].append((part, value))
        return out

    def start(self, thing: Hashable, piece: dict[Hashable, float], hold: float) -> float:
        """What a reading or a part is believed before any case of its kind: the product of
        its pieces' shares of the credit given, or one where it has no pieces."""
        belief = 1.0
        if self.made is not None:
            total = sum(piece.values())
            for one in self.made(thing):
                belief *= (piece.get(one, 0.0) + hold * self.first(one)) / (total + hold)
        return belief

    def others(self, kind: Hashable) -> dict[Hashable, float]:
        """The credit every other kind gave to pieces."""
        piece: dict[Hashable, float] = defaultdict(float)
        for other, credit in self.credit.items():
            if other != kind:
                for one, share in credit.items():
                    piece[one] += share
        return piece

    def fit(self, kind: Hashable, hold: float) -> Fit:
        """One kind under what the others credited: how likely its answers were, the log of
        each reading's belief, each reading's counts of parts, and the credit it gives."""
        piece, cases = self.others(kind), self.kinds[kind]
        logs: dict[Hashable, float] = {}
        counts: Counts = defaultdict(lambda: defaultdict(float))
        gave: list[dict[Hashable, list[tuple[Hashable, float]]]] = []
        for offer, answer in cases:
            given: dict[Hashable, list[tuple[Hashable, float]]] = {}
            for reading, parts in offer.items():
                if reading not in logs:
                    logs[reading] = log(self.start(reading, piece, hold))
                held = [(part, value, counts[reading][part] + hold * self.start(part, piece, hold)) for part, value in parts]
                right = sum(belief for _, value, belief in held if value == answer)
                logs[reading] += log(max(right / sum(belief for _, _, belief in held), self.unseen))
                given[reading] = [(part, belief / right) for part, value, belief in held if value == answer and right > 0]
                for part, share in given[reading]:
                    counts[reading][part] += share
            gave.append(given)
        credit: dict[Hashable, float] = defaultdict(float)
        likely = 0.0
        for (offer, _), given in zip(cases, gave, strict=True):
            top = max(logs[reading] for reading in offer) if offer else 0.0
            weight = {reading: exp(logs[reading] - top) for reading in offer}
            total = sum(weight.values())
            if total <= 0:
                continue
            likely += (top + log(total)) / len(cases)
            if self.made is not None:
                for reading, belief in weight.items():
                    for one in self.made(reading):
                        credit[one] += belief / total
                    for part, share in given[reading]:
                        for one in self.made(part):
                            credit[one] += share * belief / total
        return likely, logs, counts, credit

    def learn(self, cases: Iterable[tuple[X, Hashable]], kind: Hashable) -> None:
        """Add cases (what was met, the right value) of a kind and fit every kind anew,
        under the hold that makes the answers met likeliest."""
        for met, answer in cases:
            self.kinds[kind].append((self.offer(met), answer))
        best: tuple[float, float, dict[Hashable, dict[Hashable, float]], dict[Hashable, Fit]] | None = None
        middle = self.holds[len(self.holds) // 2]
        for hold in self.holds:
            self.credit, fits = {}, {}
            for _ in range(self.rounds):
                fits = {one: self.fit(one, hold) for one in self.kinds}
                self.credit = {one: fit[3] for one, fit in fits.items()}
            likely = sum(fit[0] for fit in fits.values())
            if best is None or likely > best[0] + 1e-9 or (abs(likely - best[0]) <= 1e-9 and hold == middle):
                best = (likely, hold, self.credit, fits)
        if best is not None:
            _, self.hold, self.credit, fits = best
            self.fitted = {one: (fit[1], fit[2]) for one, fit in fits.items()}

    def believed(self, met: X, kind: Hashable) -> dict[Hashable, float]:
        """The belief in each reading proposed for what was met, summing to one. Readings
        never met in the kind count only where none proposed was met there."""
        logs, piece = self.fitted.get(kind, ({}, {}))[0], self.others(kind)
        proposed = list(self.offer(met))
        if any(reading in logs for reading in proposed):
            proposed = [reading for reading in proposed if reading in logs]
        at = {reading: logs[reading] if reading in logs else log(self.start(reading, piece, self.hold)) for reading in proposed}
        top = max(at.values(), default=0.0)
        total = sum(exp(one - top) for one in at.values())
        return {reading: exp(one - top) / total for reading, one in at.items()}

    def says(self, met: X, kind: Hashable) -> Hashable | None:
        """The value with the most belief behind it, or ``None`` where nothing is proposed."""
        counts, piece = self.fitted.get(kind, ({}, {}))[1], self.others(kind)
        offer, behind = self.offer(met), defaultdict(float)
        for reading, belief in self.believed(met, kind).items():
            under = counts.get(reading, {})
            held = [(value, under.get(part, 0.0) + self.hold * self.start(part, piece, self.hold)) for part, value in offer[reading]]
            total = sum(one for _, one in held)
            for value, one in held:
                behind[value] += belief * one / total
        return max(behind, key=lambda value: (behind[value], repr(value))) if behind else None
