"""Models that foretell and are scored as they were in Python, one forecast at a time, to compare the kernel's with."""
from __future__ import annotations

import math
from collections.abc import Hashable, Mapping
from types import MappingProxyType

from nca.evidence.explanations import Explanations
from nca.planner.foretelling import Forecast, Model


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


class ScoredForetelling:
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

    def propose(self, name: Hashable, model: Model, share: float) -> None:
        self._sealed[name] = _Sealed(model, self._least)
        self.beliefs.propose(name, self._sealed[name], share)

    def drop(self, name: Hashable) -> None:
        self.beliefs.drop(name)
        del self._sealed[name]
