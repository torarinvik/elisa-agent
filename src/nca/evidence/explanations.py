"""Competing explanations, revised as evidence arrives (THEORY §88).

An explanation is anything with ``correct(observation) -> float``, the log of how likely an observation was,
and ``predict(action, dt)``, which moves it on between observations; a missing observation is ``None`` and is
no evidence. ``Explanations`` keeps several at once with weights, beside an open explanation, "none of these",
that gives every observation one broad likelihood. Before each observation a share of every weight is spread
over the others, so that an explanation the evidence turned against can be taken up again (88.4). A newcomer
enters with a share of the open explanation's weight and is scored only on what follows (88.3). Weights change
only on observations. What an observation is and what an explanation says of it are the host's.
"""
from __future__ import annotations

import math
from collections.abc import Callable, Hashable, Iterable, Mapping
from dataclasses import dataclass
from typing import Protocol


class Explanation(Protocol):
    """Something that says how likely each observation was, and may move on between them."""

    def predict(self, action: object = None, dt: float = 1.0) -> None:
        """Move on, after ``action`` and over ``dt``."""

    def correct(self, observation: object) -> float:
        """Take in an observation, or ``None`` where there was none, and give the log of its likelihood."""


class _Open:
    def __repr__(self) -> str:
        return "OPEN"


OPEN: Hashable = _Open()
"""The name under which the open explanation, none of the named ones, is weighed."""


@dataclass(frozen=True)
class Revision:
    """At which observation the explanation of greatest weight changed, from which and to which."""

    at: int
    before: Hashable
    after: Hashable


class Explanations:
    """Named explanations and the open one, weighed by the evidence.

    ``open`` is the log likelihood the open explanation gives every observation, or a function giving it for
    each; ``start`` is the open explanation's weight before anything is named, shared evenly among the named;
    ``prior`` gives each named one its own weight instead, the open one the rest. ``share`` is the share of each
    weight spread over the others before each observation (88.4). ``room`` is the most named explanations
    kept; past it the lightest is dropped and its weight goes to the open one.
    """

    def __init__(self, named: Mapping[Hashable, Explanation] | None = None, *, open: float | Callable[[object], float],
                 share: float = 0.0, room: int | None = None, start: float = 0.1,
                 prior: Mapping[Hashable, float] | None = None) -> None:
        if not 0.0 <= share < 1.0:
            raise ValueError("the share spread before each observation lies in [0, 1)")
        if room is not None and (type(room) is not int or room < 1):
            raise ValueError("room is a positive number of explanations or None")
        if not 0.0 < start <= 1.0:
            raise ValueError("the open explanation starts with a weight above nought")
        self.open, self.share, self.room = open, share, room
        self.named: dict[Hashable, Explanation] = {}
        self._log: dict[Hashable, float] = {OPEN: 0.0}
        self.observed = 0
        self.surprise = 0.0
        self.revisions: list[Revision] = []
        given = dict(named or {})
        if prior is not None:
            if set(prior) != set(given) or not all(weight >= 0.0 for weight in prior.values()) or not (
                    math.fsum(prior.values()) < 1.0):
                raise ValueError("a prior gives each named explanation a weight, together below one")
            start = 1.0 - math.fsum(prior.values())
        if given:
            weights = prior or dict.fromkeys(given, (1.0 - start) / len(given))
            self._log = {OPEN: math.log(start), **{name: math.log(weight) if weight > 0.0 else -math.inf
                                                   for name, weight in weights.items()}}
            self.named.update(given)
        self._best = self.best()

    def weights(self) -> dict[Hashable, float]:
        """The weight of each explanation, the open one under ``OPEN``; they sum to one."""
        return {name: math.exp(value) for name, value in self._log.items()}

    def weight(self, name: Hashable) -> float:
        """The weight of one explanation; nought for a name not held."""
        return math.exp(self._log[name]) if name in self._log else 0.0

    def best(self) -> Hashable:
        """The explanation of greatest weight, the open one where it is."""
        return max(self._log, key=lambda name: self._log[name])

    def wanted(self, level: float) -> bool:
        """Whether the open explanation weighs more than ``level``: a new explanation is wanted (88.2)."""
        return self.weight(OPEN) > level

    def predict(self, action: object = None, dt: float = 1.0) -> None:
        """Move every named explanation on, and spread the share."""
        for explanation in self.named.values():
            explanation.predict(action, dt)
        count = len(self._log)
        if self.share > 0.0 and count > 1:
            weights = self.weights()
            spread = {name: (1.0 - self.share) * weight + self.share * (1.0 - weight) / (count - 1)
                      for name, weight in weights.items()}
            self._log = {name: math.log(weight) if weight > 0.0 else -math.inf for name, weight in spread.items()}

    def observe(self, observation: object) -> float:
        """Revise the weights by an observation and give its surprise; a missing one moves no weight."""
        likely = {name: explanation.correct(observation) for name, explanation in self.named.items()}
        if observation is None:
            self.surprise = 0.0
            return 0.0
        broad = self.open(observation) if callable(self.open) else self.open
        likely[OPEN] = broad
        joint = {name: value + likely[name] for name, value in self._log.items()}
        whole = _log_sum(joint.values())
        if whole == -math.inf:
            raise ValueError("no explanation, not even the open one, allows this observation")
        self._log = {name: value - whole for name, value in joint.items()}
        self.observed += 1
        self.surprise = -whole
        best = self.best()
        if best != self._best:
            self.revisions.append(Revision(self.observed, self._best, best))
            self._best = best
        return self.surprise

    def propose(self, name: Hashable, explanation: Explanation, share: float = 0.5) -> None:
        """Let a newcomer in with ``share`` of the open explanation's weight; it is scored from now on (88.3)."""
        if name in self._log:
            raise ValueError(f"an explanation named {name!r} is already held")
        if not 0.0 < share < 1.0:
            raise ValueError("a newcomer takes a share of the open weight strictly between nought and one")
        if self.room is not None and len(self.named) >= self.room:
            self.drop(min(self.named, key=lambda held: self._log[held]))
        self.named[name] = explanation
        self._log[name] = self._log[OPEN] + math.log(share)
        self._log[OPEN] += math.log1p(-share)

    def drop(self, name: Hashable) -> Explanation:
        """Let a named explanation go; its weight goes to the open one."""
        if name is OPEN or name not in self.named:
            raise ValueError("only a named explanation that is held can be dropped")
        self._log[OPEN] = _log_sum([self._log[OPEN], self._log.pop(name)])
        if self._best == name:
            self._best = self.best()
        return self.named.pop(name)


def _log_sum(values: Iterable[float]) -> float:
    held = [value for value in values if value != -math.inf]
    if not held:
        return -math.inf
    top = max(held)
    return top + math.log(math.fsum(math.exp(value - top) for value in held))
