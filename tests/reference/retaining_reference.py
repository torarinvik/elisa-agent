"""The functions of the ``retaining`` kernel in plain Python, for comparison with it.

Routes, records and keys are numbers here, as they are in the kernel. The functions of plasticity take exact
rationals too, which the kernel rounds.
"""
from __future__ import annotations

import math
from collections import deque
from collections.abc import MutableSequence, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, TypedDict

from nca.stats import family_audit_alpha

Real = float | Fraction


class PoolError(RuntimeError):
    """What the kernel raises where cases do not go together or there is no room for them."""

    def __init__(self, variant: str) -> None:
        super().__init__(variant)
        self.variant = variant


def decision_level(risk: float, index: int) -> float:
    try:
        return family_audit_alpha(risk, (index + 1) * (index + 2))
    except ValueError:
        return -1.0


def required_cases(tolerance: float, level: float) -> int:
    numerator, denominator = math.nextafter(-math.log(level), math.inf).as_integer_ratio()
    # Zero losses in m cases miss at most (1 - ε) ^ m, so the rate is -log(1 - ε), rounded down.
    rate = max(tolerance, math.nextafter(-math.log1p(-tolerance), 0.0))
    epsilon, scale = rate.as_integer_ratio()
    top, bottom = numerator * scale, denominator * epsilon
    return max(1, (top + bottom - 1) // bottom)


class Xoshiro:
    """Xoshiro256** seeded by SplitMix64, as Blackman and Vigna publish them."""

    _MASK = 2 ** 64 - 1

    def __init__(self, seed: int) -> None:
        self.words = []
        for step in range(1, 5):
            word = (seed + step * 0x9E3779B97F4A7C15) & self._MASK
            word = ((word ^ (word >> 30)) * 0xBF58476D1CE4E5B9) & self._MASK
            word = ((word ^ (word >> 27)) * 0x94D049BB133111EB) & self._MASK
            self.words.append(word ^ (word >> 31))

    def _turned(self, word: int, places: int) -> int:
        return ((word << places) | (word >> (64 - places))) & self._MASK

    def next(self) -> int:
        first, second, third, fourth = self.words
        found = self._turned((second * 5) & self._MASK, 7) * 9 & self._MASK
        third, fourth = third ^ first, fourth ^ second
        self.words = [first ^ fourth, second ^ third, third ^ ((second << 17) & self._MASK), self._turned(fourth, 45)]
        return found

    def below(self, bound: int) -> int:
        """Any number below the bound, each as likely."""
        while (found := self.next()) < 2 ** 64 % bound:
            pass
        return found % bound

    def shuffle(self, items: MutableSequence[Any]) -> None:
        for place in range(len(items) - 1, 0, -1):
            other = self.below(place + 1)
            items[place], items[other] = items[other], items[place]


@dataclass
class _Pool:
    cases: list[tuple[int, int]] = field(default_factory=list)
    drawn: int = 0
    known: dict[int, int] = field(default_factory=dict)
    retired: set[int] = field(default_factory=set)


@dataclass
class _Pools:
    tolerance: float
    risk: float
    most: int
    generator: Xoshiro
    pools: dict[int, _Pool] = field(default_factory=dict)
    kept: int = 0
    decisions: int = 0


class Draw(TypedDict):
    decision: int
    cases: int


def open_pools(tolerance: float, risk: float, most: int, seed: int) -> _Pools:
    return _Pools(tolerance, risk, most, Xoshiro(seed))


def admit(kept: _Pools, routes: Sequence[int], ends: Sequence[int], numbers: Sequence[int], right: Sequence[int]) -> None:
    # Reject the whole batch before advancing the shuffle.
    pending, total, start = {}, kept.kept, 0
    for route, stop in zip(routes, ends, strict=True):
        pool, fresh = kept.pools.get(route, _Pool()), []
        for number, bit in zip(numbers[start:stop], right[start:stop], strict=True):
            if pool.known.get(number, bit) != bit:
                raise PoolError("Disagree")
            if number not in pool.known and number not in pool.retired:
                fresh.append((number, bit))
        total += len(fresh)
        if total > kept.most:
            raise PoolError("Full")
        pending[route], start = fresh, stop
    for route, fresh in pending.items():
        kept.generator.shuffle(fresh)
        pool = kept.pools.setdefault(route, _Pool())
        pool.cases.extend(fresh)
        pool.known.update(fresh)
    kept.kept = total


def pool_sizes(kept: _Pools, route: int) -> list[int]:
    pool = kept.pools.get(route)
    return [-1, -1] if pool is None else [pool.drawn, len(pool.cases) - pool.drawn]


def pool_cases(kept: _Pools, route: int, first: int, count: int) -> list[int]:
    return [number for number, _ in kept.pools.get(route, _Pool()).cases[first:first + count]]


def pool_marks(kept: _Pools, route: int, first: int, count: int) -> list[int]:
    return [bit for _, bit in kept.pools.get(route, _Pool()).cases[first:first + count]]


def pool_numbers(kept: _Pools) -> list[int]:
    return [number for pool in kept.pools.values() for number in (*pool.known, *pool.retired)]


def draw(kept: _Pools, routes: Sequence[int]) -> Draw:
    level = decision_level(kept.risk, kept.decisions)
    try:
        cases = required_cases(kept.tolerance, family_audit_alpha(level, len(routes)))
    except ValueError:
        raise PoolError("Limit") from None
    if any(pool_sizes(kept, route)[1] < cases for route in routes):
        return Draw(decision=-1, cases=cases)
    for route in routes:
        kept.pools[route].drawn += cases
    kept.decisions += 1
    return Draw(decision=kept.decisions - 1, cases=cases)


def withdraw(kept: _Pools, numbers: Sequence[int], lost: MutableSequence[int]) -> None:
    gone = frozenset(numbers)
    for place, pool in enumerate(kept.pools.values()):
        drawn = [case for case in pool.cases[:pool.drawn] if case[0] not in gone]
        unused = [case for case in pool.cases[pool.drawn:] if case[0] not in gone]
        lost[place] = len(pool.cases) - pool.drawn - len(unused)
        kept.kept -= len(pool.cases) - len(drawn) - len(unused)
        pool.retired.update(number for number, _ in pool.cases[:pool.drawn] if number in gone)
        pool.cases, pool.drawn, pool.known = drawn + unused, len(drawn), dict(drawn + unused)


class KeyState(TypedDict):
    plasticity: Real
    need: Real
    open: bool
    needed: bool


@dataclass
class _Plasticity:
    open_at: Real
    close_at: Real
    initial: Real
    rate: Real
    keys: dict[int, KeyState] = field(default_factory=dict)


def open_plasticity(open_at: Real, close_at: Real, initial: Real, rate: Real) -> _Plasticity:
    return _Plasticity(open_at, close_at, initial, rate)


def plasticity_of(kept: _Plasticity, key: int) -> KeyState:
    return kept.keys.get(key) or KeyState(plasticity=kept.initial, need=kept.initial, open=False, needed=False)


def regulate(kept: _Plasticity, key: int, plasticity: Real, need: Real) -> None:
    before = plasticity_of(kept, key)

    def stands(value: Real, opened: bool) -> bool:
        return kept.close_at < value if opened else kept.open_at <= value

    kept.keys[key] = KeyState(plasticity=plasticity, need=need, open=stands(plasticity, before["open"]),
                              needed=stands(need, before["needed"]))


def observe(kept: _Plasticity, key: int, surprise: Real, stability: Real) -> Real:
    before = plasticity_of(kept, key)
    regulate(kept, key, (1 - kept.rate) * before["plasticity"] + kept.rate * (surprise * (1 - stability)),
             (1 - kept.rate) * before["need"] + kept.rate * surprise)
    return kept.keys[key]["plasticity"]


def settle(kept: _Plasticity, key: int) -> None:
    kept.keys[key] = KeyState(plasticity=kept.initial, need=kept.initial, open=False, needed=False)


def allocate(kept: _Plasticity, budget: int) -> list[int]:
    states = [plasticity_of(kept, key) for key in range(max(kept.keys, default=-1) + 1)]
    weights = {key: Fraction(state["plasticity"]) for key, state in enumerate(states) if state["open"]}
    total = sum(weights.values())
    if total <= 0:
        return [-1] * len(states)
    shares = {key: budget * weight / total for key, weight in weights.items()}
    granted = [int(shares[key]) if key in shares else -1 for key in range(len(states))]
    order = sorted(weights, key=lambda key: -(shares[key] - granted[key]))
    for key in order[:budget - sum(granted[key] for key in weights)]:
        granted[key] += 1
    return granted


class Shown(TypedDict):
    earlier: int
    before: float
    latest: int
    recent: float
    familiar: float
    elsewhere: float


class Levels(TypedDict):
    low: float
    nearly: float
    half: float
    delta: float


def allowance(earlier: int, latest: int, delta: float) -> float:
    if not earlier or not latest:
        return math.inf
    return math.sqrt((1.0 / earlier + 1.0 / latest) * (-math.log(delta)) / 2.0)


def reason(shown: Shown, levels: Levels) -> int:
    if not shown["latest"] or shown["recent"] <= levels["low"]:
        return 0
    if not shown["earlier"]:
        return 2
    if shown["recent"] - shown["before"] <= allowance(shown["earlier"], shown["latest"], levels["delta"]):
        return 1 if shown["before"] <= levels["low"] else 2
    if 0.0 <= shown["elsewhere"] <= levels["low"]:
        return 3
    if shown["familiar"] < levels["half"]:
        return 4
    return 5 if shown["recent"] < levels["nearly"] else 6


@dataclass
class _Cases:
    latest: int
    delta: float
    recent: dict[int, deque[tuple[bool, bool]]] = field(default_factory=dict)
    earlier: dict[int, tuple[int, int]] = field(default_factory=dict)


def open_cases(latest: int, low: float, nearly: float, half: float, delta: float) -> _Cases:
    return _Cases(latest, delta)


def shown_cases(kept: _Cases, key: int) -> Shown:
    latest, (count, failed) = kept.recent.get(key, ()), kept.earlier.get(key, (0, 0))
    failures = [familiar for failure, familiar in latest if failure]
    return Shown(earlier=count, before=failed / count if count else 0.0, latest=len(latest),
                 recent=len(failures) / len(latest) if latest else 0.0,
                 familiar=sum(failures) / len(failures) if failures else 1.0, elsewhere=-1.0)


def note_case(kept: _Cases, key: int, failed: bool, familiar: bool) -> None:
    latest = kept.recent.setdefault(key, deque())
    latest.append((failed, familiar))
    if len(latest) > kept.latest:
        gone, _ = latest.popleft()
        shown = shown_cases(kept, key)
        if shown["recent"] - shown["before"] <= allowance(shown["earlier"], shown["latest"], kept.delta):
            count, failures = kept.earlier.get(key, (0, 0))
            kept.earlier[key] = count + 1, failures + gone


def settle_cases(kept: _Cases, key: int) -> None:
    kept.recent.pop(key, None)
    kept.earlier.pop(key, None)


@dataclass
class _Due:
    windows: int
    held: dict[int, int] = field(default_factory=dict)


def open_due(windows: int) -> _Due:
    return _Due(windows)


def note_due(kept: _Due, key: int, calls: bool) -> bool:
    kept.held[key] = min(kept.windows, kept.held.get(key, 0) + 1) if calls else 0
    return kept.held[key] >= kept.windows


def settle_due(kept: _Due, key: int) -> None:
    kept.held.pop(key, None)


@dataclass
class _Test:
    cases: int
    most: int
    limit: int
    tested: int = 0
    batch: int = 1
    drawn: int = 0
    errors: int = 0


def open_test(cases: int, most: int, limit: int) -> _Test:
    return _Test(cases, most, limit)


def test_wanted(kept: _Test) -> int:
    if kept.errors > kept.most:
        return 0
    return min(kept.batch, kept.cases - kept.tested, kept.limit or kept.cases)


def test_came(kept: _Test, count: int) -> bool:
    kept.drawn += count
    return count == test_wanted(kept)


def test_noted(kept: _Test, right: bool) -> bool:
    kept.errors += not right
    return kept.errors <= kept.most


def test_finished(kept: _Test) -> None:
    count = test_wanted(kept)
    kept.tested, kept.batch = kept.tested + count, 2 * count


def test_counts(kept: _Test) -> list[int]:
    return [kept.drawn, kept.errors]


def contradictions_needed(cases: int, tolerance: float, confidence: float, index: int) -> int:
    level, epsilon = Fraction(confidence) / ((index + 1) * (index + 2)), Fraction(tolerance)
    return next((count for count in range(1, cases // 2 + 1)
                 if math.comb(cases, count) * epsilon ** count <= level), -1)
