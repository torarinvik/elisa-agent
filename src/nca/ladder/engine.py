"""Budgeted refinement over calibrated expert ladders.

Elisa goes through the climb (``native/ladder/climbs``): what is read next, when the charges meet the target and when to
give up. It asks for each reading and charge, and for what only the caller's functions can tell.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
import math
from numbers import Integral
from typing import Any

from nca import ladder as _ladder
from nca.buffers import room
from nca.ladder import (Decision, DecisionKey, MissingCalibrationError, RankedObservation, RankedReading, Rung, _kernel,
                        decision_key)

_SETTLED, _UNDETERMINED = -1, -2
_REFUSALS = {
    "Shape": "certificate charges must have valid item indices, each once",
    "Charge": "certificate charges must have a finite total of finite nonnegative values",
    "Cost": "next invocation cost must be finite and nonnegative",
    "Score": "climb priority must not be NaN",
    "Host": "a reading, charge, floor or score must be a number",
}


@dataclass
class Refinement:
    readings: list[memoryview | RankedReading]
    cost: float
    bound: float
    abstained: bool
    available: bool = True


class _Unavailable(Exception):
    """An item's decision has no temperature at its present rung."""

    def __init__(self, item: int) -> None:
        self.item = item


# What a plain rung is read with in one step, unless a caller set one of them on the rung.
_READINGS: frozenset[str] = frozenset(("observe", "observe_ranked", "reading", "risk"))


class _Readings:
    """What the items were last seen to be, and what their rungs make of it."""

    def __init__(self, values: Sequence[Any], ladders: Sequence[Sequence[Rung]], ranked: bool) -> None:
        self.values, self.ladders, self.ranked = values, ladders, ranked
        self.levels = array("q", bytes(8 * len(values)))
        self.observations: list[Any] = [None] * len(values)
        self.readings: list[Any] = [room("d", 0)] * len(values)
        # Each item's readings with the rungs so far.
        self.history: list[list[Any]] = [[] for _ in values]
        # What was asked of each item's present reading. It is worked out once, also where a temperature is missing.
        self._asked: list[dict[tuple[str, DecisionKey], Any]] = [{} for _ in values]

    def read(self, item: int, level: int, decision: Decision = None, *, charged: bool = False) -> float | None:
        """Read an item with a rung, and give the risk of a decision too if ``charged`` and the rung is a plain one."""
        rung, risk = self.ladders[item][level], None
        if charged and type(rung) is Rung and _READINGS.isdisjoint(vars(rung)):
            observation, numeric, risk = rung.read(self.values[item], decision, self.ranked)
            seen = observation if self.ranked else observation.logits
            risk = -1.0 if risk is None else risk
        else:
            seen = rung.observe_ranked(self.values[item]) if self.ranked else rung.observe(self.values[item])
            numeric = rung.reading(seen)
        self.levels[item], self.observations[item], self._asked[item] = level, seen, {}
        self.readings[item] = (RankedReading(tuple(numeric.tolist()), seen.weights)
                               if isinstance(seen, RankedObservation) else numeric)
        self.history[item].append(self.readings[item])
        return risk

    def _found(self, kind: str, item: int, key: DecisionKey) -> Any:
        rung, seen, reading = self.ladders[item][self.levels[item]], self.observations[item], self.readings[item]
        try:
            if kind == "risk":
                return rung.risk(seen, key, reading=None if isinstance(reading, RankedReading) else reading)
            if kind == "distribution":
                return rung.distribution(seen, key)
            # A rung that has its own distribution and no logarithms of it is asked for the former.
            if type(rung).log_distribution is Rung.log_distribution and type(rung).distribution is not Rung.distribution:
                return self.ask("distribution", item, key).double().log()
            return rung.log_distribution(seen, key)
        except MissingCalibrationError:
            return None

    def ask(self, kind: str, item: int, decision: Decision) -> Any:
        asked, key = self._asked[item], (kind, decision_key(decision))
        if key not in asked:
            asked[key] = self._found(kind, item, key[1])
        found = asked[key]
        if found is None:
            raise _Unavailable(item)
        return found

    def risk(self, item: int, decision: Decision) -> float:
        found: float = self.ask("risk", item, decision)
        return found

    def charge(self, item: int, decision: Decision) -> float:
        """The risk of a decision, or -1 where it has no temperature."""
        try:
            return self.risk(item, decision)
        except _Unavailable:
            return -1.0

    def distribution(self) -> _ladder.Distribution:
        return _ladder.Distribution(lambda item, decision: self.ask("distribution", item, decision),
                                    self.levels.__getitem__,
                                    log_lookup=lambda item, decision: self.ask("log", item, decision))


def _above(charge: Any) -> float:
    """A charge as a binary64 number that is not below it."""
    number = float(charge)
    return math.nextafter(number, math.inf) if charge > number else number


def _charges(account: Mapping[int, float]) -> tuple[int, tuple[int, ...], tuple[float, ...]]:
    if any(type(item) is not int and (isinstance(item, bool) or not isinstance(item, Integral)) for item in account):
        raise ValueError(_REFUSALS["Shape"])
    return _SETTLED, tuple(map(int, account)), tuple(map(_above, account.values()))


def _floor(floor: _ladder.Floor, seen: _Readings, settled: list[int]) -> float:
    try:
        return _ladder._lower_values([floor(seen.readings, seen.risk, frozenset(settled))])[0]
    except _Unavailable:
        return 0.0  # An unavailable floor cannot justify early abstention.


def climbed(values: Sequence[Any], ladders: Sequence[Sequence[Rung]], targets: Sequence[float],
            start: int = 0, classes: Sequence[Decision] | None = None,
            certificate: _ladder.Certificate | None = None, floor: _ladder.Floor | None = None,
            additive_floor: bool = False, stops: Sequence[_ladder.Stop | None] = (),
            observe: Callable[[Refinement], None] | None = None, *,
            priority: _ladder.ClimbPriority | None = None, ranked: bool = False) -> list[Refinement]:
    """Refine as ``refine`` does, once for several targets, or at the least target for each of several stopping policies.

    Each refinement is the first state that meets its target or that its policy stops at, or the last where there is none.
    """
    if any(math.isnan(target) or target < 0 for target in targets):
        raise ValueError("target must be nonnegative and not NaN")
    decisions = list(classes) if classes is not None else [None] * len(values)
    if len(decisions) != len(values):
        raise ValueError("classes must contain exactly one decision per value")
    if len(ladders) != len(values) or any(not ladder for ladder in ladders):
        raise ValueError("ladders must contain one nonempty ladder per value")
    seen, delta = _Readings(values, ladders, ranked), min(targets)
    fixed = certificate is None and all(map(_ladder._fixed_decision, decisions))
    charges = array("d", [0.0] * len(values))

    def read(item: int, level: int) -> None:
        risk = seen.read(item, level, decisions[item], charged=fixed)
        if fixed:
            charges[item] = seen.charge(item, decisions[item]) if risk is None else risk

    def charge(item: int) -> float:
        return charges[item] if fixed else seen.charge(item, decisions[item])

    def account() -> tuple[int, tuple[int, ...], tuple[float, ...]]:
        try:
            charged = (certificate(seen.readings, seen.risk, seen.distribution()) if certificate is not None else
                       {i: seen.risk(i, decision) for i, decision in enumerate(decisions)})
        except _Unavailable as missing:
            return missing.item, (), ()
        return (_UNDETERMINED, (), ()) if charged is None else _charges(charged)

    def reached(bound: float, spent: float) -> None:
        if observe is not None:
            available = math.isfinite(bound)
            observe(Refinement(list(seen.readings), spent, bound, not available or bound > delta, available))

    def stopped(policy: int, bound: float, remaining: float, spent: float) -> bool:
        stop = stops[policy]
        return stop is not None and bool(stop(_ladder.State(bound, remaining, spent)))

    kernel, by_cost = _kernel("decoding"), priority is _ladder.charge_per_cost
    host = (read, charge, account, reached, lambda settled: _floor(floor, seen, settled) if floor is not None else 0.0,
            stopped, priority)
    try:
        answers = kernel.climbed(
            array("q", map(len, ladders)), array("d", (rung.cost for ladder in ladders for rung in ladder)), max(start, 0),
            0 if priority is None else 1 if by_cost else 2,
            not fixed, certificate is None and floor is None and additive_floor, floor is not None,
            array("d", [delta] if stops else targets), len(stops), host)
    except kernel.ClimbError as error:
        raise ValueError(_REFUSALS[error.variant]) from error
    return [Refinement([seen.history[item][level] for item, level in enumerate(answer["levels"])], answer["spent"],
                       answer["bound"], answer["abstained"], answer["available"]) for answer in answers]


def refine(values: Sequence[Any], ladders: Sequence[Sequence[Rung]], delta: float,
           start: int = 0, classes: Sequence[Decision] | None = None,
           certificate: _ladder.Certificate | None = None, floor: _ladder.Floor | None = None,
           additive_floor: bool = False, stop: _ladder.Stop | None = None,
           trace: list[_ladder.State] | None = None,
           observe: Callable[[Refinement], None] | None = None, *,
           priority: _ladder.ClimbPriority | None = None, ranked: bool = False) -> Refinement:
    """Read ``values[i]`` with ``ladders[i]``, refining until the bound meets ``delta``.

    Each value requires one nonempty ladder and, when supplied, one decision.
    Every item starts at rung ``min(start, top)``, reading each rung below it.
    The bound sums the charges of ``certificate``'s account; by default every
    item ``i`` is charged the risk of decision ``classes[i]``. While it exceeds
    ``delta`` the open item with the largest charge climbs a rung; if the
    readings determine no answer, the riskiest item. A supplied ``priority``
    instead ranks open items using their index, charge and next invocation
    cost; it must not mutate the refinement state. ``observe`` receives each
    state, including the initial and terminal states, with an independent
    outer reading list. Observers must not mutate the reading tensors. Experts,
    ladders and calibration parameters must remain fixed during a run. When
    ``ranked`` is enabled, readings preserve the original weight ordering;
    the certificate and downstream consumer must use that ordering to choose.
    Missing restricted calibration makes the account unavailable; refinement
    may climb another rung and abstains if no usable account is found.
    """
    def traced(state: _ladder.State) -> bool:
        if trace is not None:
            trace.append(state)
        return stop is not None and bool(stop(state))

    return climbed(values, ladders, [delta], start, classes, certificate, floor, additive_floor,
                   () if stop is None and trace is None else [traced], observe, priority=priority, ranked=ranked)[0]
