"""Foretold before acting, compared afterwards (THEORY §89.3).

Each model foretells, before an action is taken, a chance for each outcome it may bring. The forecasts are
sealed until the outcome is seen, then scored by the log of the chance each gave it (89.4: the score is proper;
89.5: a forecast made afterwards would score the most and tell nothing). The models are the competing
explanations of §88: weighed against an open "none of these" whose score is the same for every outcome, so that
when no model foretells well the open one grows and it is time to plan again or to learn. The models and
outcomes are the caller's.
"""

from __future__ import annotations

import math
from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any

from nca import native
from nca.evidence.explanations import OPEN, Explanations

Model = Callable[[object], Mapping[Hashable, float]]


@dataclass(frozen=True)
class Forecast:
    """What one model foretold of one action, and what came of it."""

    model: Hashable
    action: object
    chances: Mapping[Hashable, float]
    outcome: Hashable
    score: float


class _Sealed:
    """One model as an explanation: it foretells at ``predict`` and is scored at ``correct`` on that forecast."""

    def __init__(self, model: Model, least: float) -> None:
        self.model, self.least = model, least
        self.pending: Mapping[Hashable, float] | None = None
        self.action: object = None

    def predict(self, action: object = None, dt: float = 1.0) -> None:
        self.action, self.pending = action, MappingProxyType(dict(self.model(action)))

    def correct(self, observation: object) -> float:
        if observation is None or self.pending is None:
            return 0.0
        return math.log(max(self.pending.get(observation, 0.0), self.least))


class Foretelling:
    """Models that foretell outcomes before acting and are believed by how well they did.

    ``open`` is the log score of "none of these" for every outcome, for example the log of one over the number
    of outcomes; ``least`` is the smallest chance a forecast is taken to give, so that an outcome a model ruled
    out costs it much but not everything; ``share`` is the fixed share of §88.4.
    """

    def __init__(self, models: Mapping[Hashable, Model], *, open: float, least: float = 1e-6,
                 share: float = 0.0) -> None:
        self._sealed = {name: _Sealed(model, least) for name, model in models.items()}
        self._least = least
        self.beliefs = Explanations(self._sealed, open=open, share=share)
        self.record: list[Forecast] = []
        self._waiting = False

    def prepare(self, actions: Sequence[Hashable], outcomes: Sequence[Hashable]) -> ForecastBatch:
        """Snapshot stationary forecasts and current beliefs for long episodes."""
        if self._waiting:
            raise ValueError("score the outstanding forecast before preparing a batch")
        return ForecastBatch(self, actions, outcomes)

    def foretell(self, action: object) -> dict[Hashable, Mapping[Hashable, float]]:
        """Each model's chances for what ``action`` will bring, sealed until ``seen``."""
        if self._waiting:
            raise ValueError("the outcome of the last action foretold has not been seen")
        self.beliefs.predict(action)
        self._waiting = True
        return {name: sealed.pending if sealed.pending is not None else {} for name, sealed in self._sealed.items()}

    def seen(self, outcome: Hashable) -> float:
        """Score every sealed forecast on what came, and give the surprise of the mixture."""
        if not self._waiting:
            raise ValueError("an outcome can be scored only against a forecast made before it")
        surprise = self.beliefs.observe(outcome)
        for name, sealed in self._sealed.items():
            if name in self.beliefs.named and sealed.pending is not None:
                self.record.append(Forecast(name, sealed.action, sealed.pending, outcome, sealed.correct(outcome)))
            sealed.pending = None
        self._waiting = False
        return surprise

    def weights(self) -> dict[Hashable, float]:
        return self.beliefs.weights()

    def best(self) -> Hashable:
        return self.beliefs.best()

    def unforeseen(self, level: float) -> bool:
        """Whether "none of these" weighs more than ``level``: no model foretells well, so plan again."""
        return self.beliefs.weight(OPEN) > level


def _unpack_pair(row: Iterable[Hashable | None]) -> tuple[Hashable, Hashable | None]:
    action, outcome = row
    return action, outcome


class ForecastBatch:
    """An independent, stationary forecast model and streaming belief state."""

    def __init__(self, source: Foretelling, actions: Sequence[Hashable], outcomes: Sequence[Hashable]) -> None:
        self._kernel = kernel = native.required("forecasting")
        self._actions = {action: index for index, action in enumerate(actions)}
        self._outcomes = {outcome: index for index, outcome in enumerate(outcomes)}
        if (not actions or not outcomes or None in self._outcomes
                or len(self._actions) != len(actions) or len(self._outcomes) != len(outcomes)):
            raise ValueError("actions and outcomes need distinct labels, with None reserved for missing evidence")
        names = tuple(source.beliefs.named)
        if OPEN in names or any(source.beliefs.named[name] is not source._sealed.get(name) for name in names):
            raise ValueError("batch forecasting requires stationary forecast models")
        broad = source.beliefs.open
        if callable(broad):
            raise ValueError("batch forecasting requires a constant open log likelihood")
        weights = source.beliefs.log_weights()
        self._names = tuple(weights)
        probabilities = array("d")
        for action in actions:
            for name in names:
                chances = source._sealed[name].model(action)
                if not chances.keys() <= self._outcomes.keys():
                    raise ValueError("forecast has an outcome outside the declared domain")
                probabilities.extend(chances.get(outcome, 0.) for outcome in outcomes)
        try:
            self._kept = kernel.seal(len(actions), len(outcomes), probabilities, source._least, broad, source.beliefs.share,
                                     array("d", weights.values()))
        except kernel.ForecastError as error:
            raise ValueError("forecast probabilities must be in [0, 1] and the floor in (0, 1]") from error

    def __getstate__(self) -> dict[str, Any]:
        return vars(self) | {"_kernel": None, "_kept": bytes(self._kernel.saved(self._kept))}

    def __setstate__(self, state: dict[str, Any]) -> None:
        self.__dict__.update(state, _kernel=native.required("forecasting"))
        try:
            self._kept = self._kernel.opened(state["_kept"])
        except self._kernel.ForecastError as error:
            raise ValueError("the saved forecasts are damaged") from error

    def score(self, episode: Iterable[tuple[Hashable, Hashable | None]]) -> float:
        """Assimilate action/outcome pairs in order and return their total surprise."""
        items = iter(episode)
        # One spare slot lets the same call see exhaustion. Unknown-length
        # iterators grow geometrically without replaying any observations.
        capacity = len(episode) + 1 if type(episode) in (tuple, list) else 64
        rows = array("q", [0]) * (2 * capacity)
        start = 0
        while True:
            count = self._kernel.pack_episode(
                items, tuple, _unpack_pair, self._actions, self._outcomes, None, memoryview(rows)[2 * start:])
            if count < 0:
                raise ValueError("forecast episode contains an undeclared action or outcome or a malformed pair")
            start += count
            if start < capacity:
                return self.score_encoded(memoryview(rows)[:2 * start])
            rows *= 2
            capacity *= 2

    def score_encoded(self, rows: Sequence[int]) -> float:
        """Score a flat buffer of action/outcome codes, with -1 for a missing outcome."""
        try:
            surprise: float = self._kernel.score(self._kept, rows)
        except self._kernel.ForecastError as error:
            if error.code == 3:
                raise ValueError("no explanation, not even the open one, allows this observation") from error
            raise ValueError(f"invalid installed forecast or episode: {error}") from error
        return surprise

    def weights(self) -> dict[Hashable, float]:
        """Current weights, including the open explanation."""
        return dict(zip(self._names, self._kernel.weights(self._kept), strict=True))
