"""The functions of the ``choosing`` kernel in Python alone, for ``NCA_NATIVE=0`` and for comparison with it.

Experts, actions and things are numbers here, as they are in the kernel.
"""
from __future__ import annotations

import heapq
import math
from collections import defaultdict, deque
from collections.abc import Sequence
from dataclasses import dataclass, field
from operator import mul
from typing import TypedDict

Floats = Sequence[float]


class ChoosingError(RuntimeError):
    """What the kernel raises where numbers do not fit each other."""

    def __init__(self, variant: str) -> None:
        super().__init__(variant)
        self.variant = variant


@dataclass
class _Keys:
    sharpness: float
    keys: list[tuple[int, list[float]]] = field(default_factory=list)


def open_keys(sharpness: float) -> _Keys:
    return _Keys(sharpness)


def _fits(kept: _Keys, vector: Floats) -> bool:
    return len(vector) > 0 and all(map(math.isfinite, vector)) and (
        not kept.keys or len(vector) == len(kept.keys[0][1]))


def add_key(kept: _Keys, owner: int, key: Floats) -> None:
    if not _fits(kept, key):
        raise ChoosingError("Shape")
    kept.keys.append((owner, list(key)))


def key_count(kept: _Keys) -> int:
    return len(kept.keys)


def _cosine(left: Floats, right: Floats) -> float:
    first, second = max(map(abs, left)), max(map(abs, right))
    if first == 0.0 or second == 0.0:
        return 0.0
    left, right = [value / first for value in left], [value / second for value in right]
    lengths = math.hypot(*left) * math.hypot(*right)
    return min(max(math.fsum(map(mul, left, right)) / lengths, -1.0), 1.0)


def chances(kept: _Keys, experts: Sequence[int], description: Floats) -> list[float]:
    if not _fits(kept, description):
        raise ChoosingError("Shape")
    places = {expert: place for place, expert in enumerate(experts) if expert >= 0}
    cosines = [(places[owner], _cosine(key, description)) for owner, key in kept.keys if owner in places]
    if not cosines:
        return [1.0 / len(experts)] * len(experts)
    shift = max(cosine for _, cosine in cosines) if kept.sharpness > 350.0 else 1.0
    weights = [math.exp(kept.sharpness * (-1.0 - shift)) if expert < 0 else 0.0 for expert in experts]
    for place, cosine in cosines:
        weights[place] += math.exp(kept.sharpness * (cosine - shift))
    whole = sum(weights)
    return [weight / whole for weight in weights] if whole > 0.0 else weights


@dataclass
class _Allowance:
    rate: float
    cap: float
    floor: float
    pace: float
    allowance: float
    trust: list[float]
    given_up: float = 0.0


class Proposed(TypedDict):
    place: int
    worth: float
    gap: float
    shares: list[float]


def open_allowance(rate: float, cap: float, floor: float, pace: float, start: float, trust: float,
                   signals: int) -> _Allowance:
    return _Allowance(rate, cap, floor, pace, min(start, cap), [max(trust, floor)] * signals)


def allowance_state(kept: _Allowance) -> list[float]:
    return [kept.allowance, kept.given_up, *kept.trust]


def offer_worth(usefulness: float, knowledge: float, cost: float, risk: float, harm: float,
                opportunities: float) -> float:
    return usefulness + opportunities * knowledge - cost - risk * harm


def _worths(rows: Floats, opportunities: float, risk_limit: float) -> dict[int, float]:
    """The worth of each permitted action, by its place."""
    return {start // 5: offer_worth(*rows[start:start + 5], opportunities)
            for start in range(0, len(rows), 5) if rows[start + 3] <= risk_limit}


def worthiest(rows: Floats, opportunities: float, risk_limit: float) -> int:
    worths = _worths(rows, opportunities, risk_limit)
    return max(worths, key=worths.__getitem__, default=-1)


def propose(kept: _Allowance, rows: Floats, signals: Floats, opportunities: float, risk_limit: float) -> Proposed:
    worths = _worths(rows, opportunities, risk_limit)
    if not worths:
        return Proposed(place=-1, worth=0.0, gap=0.0, shares=[])
    width = len(kept.trust)
    spoken = {place: [trust * min(max(signal, 0.0), 1.0) for trust, signal in
                      zip(kept.trust, signals[place * width:(place + 1) * width], strict=True)] for place in worths}
    chosen = max(worths, key=lambda place: (worths[place] + sum(spoken[place]), worths[place], -place))
    first = max(worths, key=worths.__getitem__)
    bonus = sum(spoken[chosen])
    shares = [part / bonus if bonus > 0.0 else 0.0 for part in spoken[chosen]]
    if worths[first] - worths[chosen] > min(kept.allowance + kept.rate, kept.cap):
        chosen = first
    return Proposed(place=chosen, worth=worths[chosen], gap=worths[first] - worths[chosen], shares=shares)


def covers(kept: _Allowance, gap: float) -> bool:
    return 0.0 <= gap <= min(kept.allowance + kept.rate, kept.cap)


def commit(kept: _Allowance, gap: float) -> None:
    if not covers(kept, gap):
        raise ChoosingError("Allowance")
    kept.allowance = min(kept.allowance + kept.rate, kept.cap) - gap
    kept.given_up += gap


def pay_signals(kept: _Allowance, gap: float, estimate: float, shares: Floats, payment: float) -> None:
    if gap > 0.0:
        surplus = max(payment - estimate, 0.0)
        kept.trust = [max(trust + kept.pace * share * (surplus - trust), kept.floor)
                      for trust, share in zip(kept.trust, shares, strict=True)]


@dataclass
class _Branch:
    chance: float
    situation: int
    offers: list[tuple[int, float, float]]
    proposed: bool
    following: int = 0


@dataclass
class _Line:
    branches: list[_Branch] = field(default_factory=list)
    waiting: list[tuple[float, int, int]] = field(default_factory=list)
    met: set[tuple[int, int]] = field(default_factory=set)
    count: int = 0


class Turn(TypedDict):
    branch: int
    place: int
    chance: float
    check: bool


def _urgency(chance: float, cost: float) -> float:
    return chance / cost if cost > 0.0 else math.inf


def open_line() -> _Line:
    return _Line()


def clear_line(kept: _Line) -> None:
    kept.__init__()  # type: ignore[misc]


def ranked(chances: Floats, costs: Floats) -> list[int]:
    return sorted(range(len(chances)), key=lambda place: _urgency(chances[place], costs[place]), reverse=True)


def out_of_turn(chances: Floats, costs: Floats, rows: list[float], saved: list[float]) -> None:
    chance_ahead = cost_ahead = 0.0
    for place, (chance, cost) in enumerate(zip(chances, costs, strict=True)):
        rows[5 * place], saved[place] = min(chance * cost_ahead - cost * chance_ahead, 0.0), cost_ahead
        chance_ahead, cost_ahead = chance_ahead + chance, cost_ahead + cost


def _wait(kept: _Line, number: int) -> None:
    branch = kept.branches[number]
    if branch.following < len(branch.offers):
        _, chance, cost = branch.offers[branch.following]
        heapq.heappush(kept.waiting, (-_urgency(branch.chance * chance, cost), kept.count, number))
        kept.count += 1


def lead(kept: _Line, chance: float, situation: int, names: Sequence[int], chances: Floats, costs: Floats,
         proposed: bool) -> int:
    kept.branches.append(_Branch(chance, situation, list(zip(names, chances, costs, strict=True)), proposed))
    _wait(kept, len(kept.branches) - 1)
    return len(kept.branches) - 1


def take_turn(kept: _Line, number: int) -> bool:
    branch = kept.branches[number]
    met = branch.situation, branch.offers[branch.following][0]
    branch.following, branch.proposed = branch.following + 1, False
    _wait(kept, number)
    fresh = met not in kept.met
    kept.met.add(met)
    return fresh


def next_turn(kept: _Line) -> tuple[Turn]:
    while kept.waiting:
        *_, number = heapq.heappop(kept.waiting)
        branch = kept.branches[number]
        turn = Turn(branch=number, place=branch.following, check=branch.proposed,
                    chance=branch.chance * branch.offers[branch.following][1])
        if turn["check"] or take_turn(kept, number):
            return (turn,)
    return (Turn(branch=-1, place=-1, chance=0.0, check=False),)


@dataclass
class _Pay:
    confirmed: defaultdict[int, int] = field(default_factory=lambda: defaultdict(int))
    paid: defaultdict[int, float] = field(default_factory=lambda: defaultdict(float))
    usual: float = 0.0
    judged: int = 0


def open_pay() -> _Pay:
    return _Pay()


def note_paid(kept: _Pay, number: int, paid: float) -> None:
    kept.confirmed[number] += 1
    kept.paid[number] += paid


def belief(kept: _Pay, number: int) -> float:
    return (kept.paid.get(number, 0.0) + 1.0) / (kept.confirmed.get(number, 0) + 1.0)


def judge_step(kept: _Pay, paid: float) -> None:
    kept.judged += 1
    kept.usual += (paid - kept.usual) / min(kept.judged, 100)


def found_worth(kept: _Pay, share: float, saved: float, cost: float, opportunities: float) -> float:
    return share * saved - (1.0 - share) * cost + opportunities * max(share - kept.usual, 0.0)


@dataclass
class _Looks:
    rows: dict[int, tuple[int, int]] = field(default_factory=dict)
    step: int = 0


def open_looks() -> _Looks:
    return _Looks()


def note_look(kept: _Looks, number: int) -> None:
    kept.step += 1
    kept.rows[number] = kept.rows.get(number, (0, 0))[0] + 1, kept.step


def look_step(kept: _Looks) -> int:
    return kept.step


def look_rows(kept: _Looks) -> list[int]:
    return [value for number in range(max(kept.rows, default=-1) + 1) for value in kept.rows.get(number, (0, 0))]


def seldom(kept: _Looks, number: int) -> float:
    return 1.0 / math.sqrt(1.0 + kept.rows.get(number, (0, 0))[0])


def stale(kept: _Looks, number: int, lasting: float) -> float:
    times, last = kept.rows.get(number, (0, 0))
    age = kept.step - last
    return age / (age + lasting) if times else 1.0


@dataclass
class _Scores:
    width: int
    scores: dict[int, deque[float]] = field(default_factory=dict)


def open_scores(width: int) -> _Scores:
    return _Scores(width)


def note_score(kept: _Scores, number: int, score: float) -> None:
    kept.scores.setdefault(number, deque(maxlen=2 * kept.width)).append(score)


def progress(kept: _Scores, number: int) -> float:
    scores = list(kept.scores.get(number, ()))
    if len(scores) < 2 * kept.width:
        return -1.0
    return abs(math.fsum(scores[kept.width:]) - math.fsum(scores[:kept.width])) / kept.width


@dataclass
class _Practice:
    turn: int = 0
    last: dict[int, int] = field(default_factory=dict)


def open_practice() -> _Practice:
    return _Practice()


def begin_turn(kept: _Practice, back: int) -> bool:
    kept.turn += 1
    return kept.turn % back == 0


def practice_turn(kept: _Practice) -> int:
    return kept.turn


def neglected(kept: _Practice, numbers: Sequence[int]) -> int:
    return min(range(len(numbers)), key=lambda place: kept.last.get(numbers[place], 0))


def fastest(speeds: Floats, costs: Floats) -> int:
    unknown = next((place for place, speed in enumerate(speeds) if speed < 0.0), -1)
    return unknown if unknown >= 0 else max(range(len(speeds)), key=lambda place: speeds[place] / costs[place])


def practised(kept: _Practice, number: int) -> None:
    kept.last[number] = kept.turn
