"""Budgeted refinement over calibrated expert ladders.

Elisa decides what is read next, when the charges meet the target and when to give up (``native/ladder/climbing``). It
asks for each reading and charge, and for what only the caller's functions can tell.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
import math
from numbers import Integral
from typing import Any

import torch

from nca import ladder as _ladder
from nca.ladder import (Decision, DecisionKey, MissingCalibrationError, RankedObservation, RankedReading, Rung, _kernel,
                        decision_key)

_READING, _ANSWERED, _ABSTAINED, _FLOOR, _STOP, _SCORES = range(6)
_REFUSALS = {
    "Shape": "certificate charges must have valid item indices, each once",
    "Charge": "certificate charges must have a finite total of finite nonnegative values",
    "Cost": "next invocation cost must be finite and nonnegative",
    "Order": "a climb was given what it did not ask for",
    "Score": "climb priority must not be NaN",
}


@dataclass
class Refinement:
    readings: list[torch.Tensor | RankedReading]
    cost: float
    bound: float
    abstained: bool
    available: bool = True


class _Unavailable(Exception):
    """An item's decision has no temperature at its present rung."""

    def __init__(self, item: int) -> None:
        self.item = item


class _Readings:
    """What the items were last seen to be, and what their rungs make of it."""

    def __init__(self, values: Sequence[Any], ladders: Sequence[Sequence[Rung]], ranked: bool) -> None:
        self.values, self.ladders, self.ranked = values, ladders, ranked
        self.levels = array("q", bytes(8 * len(values)))
        self.observations: list[Any] = [None] * len(values)
        self.readings: list[Any] = [torch.empty(0)] * len(values)
        # What was asked of each item's present reading. It is worked out once, also where a temperature is missing.
        self._asked: list[dict[tuple[str, DecisionKey], Any]] = [{} for _ in values]

    def read(self, item: int, level: int, decision: Decision = None, *, charged: bool = False) -> float | None:
        """Read an item with a rung, and give the risk of a decision too if ``charged`` and the rung is a plain one."""
        rung, risk = self.ladders[item][level], None
        if charged and type(rung) is Rung:
            observation, numeric, risk = rung.read(self.values[item], decision, self.ranked)
            seen = observation if self.ranked else observation.logits
            risk = -1.0 if risk is None else risk
        else:
            seen = rung.observe_ranked(self.values[item]) if self.ranked else rung.observe(self.values[item])
            numeric = rung.reading(seen)
        self.levels[item], self.observations[item], self._asked[item] = level, seen, {}
        self.readings[item] = (RankedReading(tuple(numeric.tolist()), seen.weights)
                               if isinstance(seen, RankedObservation) else numeric)
        return risk

    def _found(self, kind: str, item: int, key: DecisionKey) -> Any:
        rung, seen, reading = self.ladders[item][self.levels[item]], self.observations[item], self.readings[item]
        try:
            if kind == "risk":
                return rung.risk(seen, key, reading=reading if isinstance(reading, torch.Tensor) else None)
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


def _charges(account: Mapping[int, float]) -> tuple[array[int], array[float]]:
    if any(type(item) is not int and (isinstance(item, bool) or not isinstance(item, Integral)) for item in account):
        raise ValueError(_REFUSALS["Shape"])
    return (array("q", account),
            array("d", (charge if type(charge) is float else _above(charge) for charge in account.values())))


class _Climb:
    """The climb that Elisa decides, in two arrays."""

    def __init__(self, ladders: Sequence[Sequence[Rung]], start: int, delta: float, order: int, *habits: bool) -> None:
        self._kernel = _kernel("stats")
        costs = array("d", (rung.cost for ladder in ladders for rung in ladder))
        places, numbers = self._kernel.ladder_sizes(len(ladders), len(costs))
        self._state = array("Q", bytes(8 * places)), array("d", bytes(8 * numbers))
        self.ask("begin", array("q", map(len, ladders)), costs, max(start, 0), delta, order, *habits)

    def ask(self, name: str, *arguments: Any) -> Any:
        try:
            return getattr(self._kernel, "ladder_" + name)(*self._state, *arguments)
        except self._kernel.ClimbError as error:
            raise ValueError(_REFUSALS[error.variant]) from error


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
    if math.isnan(delta) or delta < 0:
        raise ValueError("target must be nonnegative and not NaN")
    decisions = list(classes) if classes is not None else [None] * len(values)
    if len(decisions) != len(values):
        raise ValueError("classes must contain exactly one decision per value")
    if len(ladders) != len(values) or any(not ladder for ladder in ladders):
        raise ValueError("ladders must contain one nonempty ladder per value")
    seen = _Readings(values, ladders, ranked)
    by_cost = priority is _ladder.charge_per_cost
    climb = _Climb(ladders, start, delta, 0 if priority is None else 1 if by_cost else 2,
                   certificate is None and floor is None and additive_floor, floor is not None,
                   stop is not None or trace is not None)
    fixed = certificate is None and all(map(_ladder._fixed_decision, decisions))
    charges = array("d", [0.0] * len(values))

    def read(item: int, level: int) -> None:
        risk = seen.read(item, level, decisions[item], charged=fixed)
        if fixed:
            charges[item] = seen.charge(item, decisions[item]) if risk is None else risk

    def account(item: int | None) -> dict[str, Any]:
        """Charge the item that was read, or all, and learn what is wanted next."""
        if fixed:
            step = climb.ask("advance", charges if item is None else charges[item:item + 1])
        else:
            charged, unavailable = None, None
            try:
                charged = (certificate(seen.readings, seen.risk, seen.distribution()) if certificate is not None else
                           {i: seen.risk(i, decision) for i, decision in enumerate(decisions)})
            except _Unavailable as missing:
                unavailable = missing.item
            settled = charged is not None
            if charged is None:
                charged = {i: -1.0 if i == unavailable else seen.charge(i, decision)
                           for i, decision in enumerate(decisions)}
            elif any(charge < 0 for charge in charged.values()):
                raise ValueError(_REFUSALS["Charge"])
            step = climb.ask("account", *_charges(charged), settled)
        if observe is not None:
            observe(result(step))
        return dict(step)

    def result(step: Mapping[str, Any]) -> Refinement:
        available = math.isfinite(step["bound"])
        return Refinement(list(seen.readings), step["spent"], step["bound"],
                          not available or step["bound"] > delta, available)

    for item, first in enumerate(climb.ask("rungs")):
        for level in range(first + 1):
            read(item, level)
    step = account(None)
    while step["state"] not in (_ANSWERED, _ABSTAINED):
        if step["state"] == _READING:
            read(step["item"], step["rung"])
            step = account(step["item"])
            continue
        if step["state"] == _FLOOR:
            assert floor is not None
            try:
                answer = _ladder._lower_values([floor(seen.readings, seen.risk, frozenset(climb.ask("settled")))])
            except _Unavailable:
                answer = [0.0]  # An unavailable floor cannot justify early abstention.
        elif step["state"] == _STOP:
            state = _ladder.State(step["bound"], step["open"], step["spent"])
            if trace is not None:
                trace.append(state)
            answer = [float(stop is not None and stop(state))]
        else:
            assert priority is not None
            answer = [priority(place["item"], place["charge"], place["cost"]) for place in climb.ask("candidates")]
        step = climb.ask("advance", array("d", answer))
    return result(step)
