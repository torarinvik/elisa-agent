"""Foretold before acting, compared afterwards (THEORY §89.3).

Each model foretells, before an action is taken, a chance for each outcome it may bring. The forecasts are
sealed until the outcome is seen, then scored by the log of the chance each gave it (89.4: the score is proper;
89.5: a forecast made afterwards would score the most and tell nothing). The models are the competing
explanations of §88: weighed against an open "none of these" whose score is the same for every outcome, so that
when no model foretells well the open one grows and it is time to plan again or to learn. The models and
outcomes are the caller's.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from itertools import chain
from types import MappingProxyType
from typing import Any

from nca import native
from nca.evidence.explanations import OPEN

Model = Callable[[object], Mapping[Hashable, float]]


@dataclass(frozen=True)
class Forecast:
    """What one model foretold of one action, and what came of it."""

    model: Hashable
    action: object
    chances: Mapping[Hashable, float]
    outcome: Hashable
    score: float


_START = 0.1
"""What "none of these" weighs before anything is seen."""


@dataclass(frozen=True)
class _Foretold:
    """What the numbers that the kernel records stand for: an action, each model's chances and the outcomes."""

    action: object
    chances: Mapping[Hashable, Mapping[Hashable, float]]
    outcomes: list[Hashable]


class Foretelling:
    """Models that foretell outcomes before acting and are believed by how well they did.

    ``open`` is the log score of "none of these" for every outcome, for example the log of one over the number
    of outcomes; ``least`` is the smallest chance a forecast is taken to give, so that an outcome a model ruled
    out costs it much but not everything; ``share`` is the fixed share of §88.4.
    """

    def __init__(self, models: Mapping[Hashable, Model], *, open: float, least: float = 1e-6,
                 share: float = 0.0) -> None:
        self._kernel = native.required("forecasting")
        try:
            self._kept = self._kernel.open_foretelling(len(models), _START, least, open, share)
        except self._kernel.ForetellingError as error:
            raise ValueError("the share lies in [0, 1), the least chance in (0, 1] and the open log score is at most 0") from error
        # The kernel numbers models in the order they come, the open explanation nought, and never gives a number twice.
        self._models = dict(models)
        self._names: dict[int, Hashable] = dict(enumerate((OPEN, *models)))
        self._foretold: list[_Foretold] = []

    def __getstate__(self) -> dict[str, Any]:
        return vars(self) | {"_kernel": None, "_kept": bytes(self._kernel.foretelling_saved(self._kept))}

    def __setstate__(self, state: dict[str, Any]) -> None:
        if "_kept" not in state:
            raise ValueError("this foretelling was saved in an earlier form that is no longer read")
        self.__dict__.update(state, _kernel=native.required("forecasting"))
        try:
            self._kept = self._kernel.foretelling_opened(state["_kept"])
        except self._kernel.ForetellingError as error:
            raise ValueError("the saved foretelling is damaged") from error

    def _held(self) -> list[Hashable]:
        return list(map(self._names.__getitem__, self._kernel.foretelling_models(self._kept)))

    def _settled(self) -> None:
        if self._kernel.foretelling_waits(self._kept):
            raise ValueError("the outcome of the last action foretold has not been seen")

    def prepare(self, actions: Sequence[Hashable], outcomes: Sequence[Hashable]) -> ForecastBatch:
        """Snapshot stationary forecasts and current beliefs for long episodes."""
        if self._kernel.foretelling_waits(self._kept):
            raise ValueError("score the outstanding forecast before preparing a batch")
        return ForecastBatch(self, actions, outcomes)

    def foretell(self, action: object) -> dict[Hashable, Mapping[Hashable, float]]:
        """Each model's chances for what ``action`` will bring, sealed until ``seen``."""
        self._settled()
        chances = {name: dict(self._models[name](action)) for name in self._held()[1:]}
        labels = list(dict.fromkeys(chain.from_iterable(chances.values())))
        # The last column is for an outcome that no model names.
        rows = array("d", (row.get(label, 0.0) for row in chances.values() for label in (*labels, _Foretold)))
        try:
            self._kernel.foretell(self._kept, len(self._foretold), len(labels) + 1, rows)
        except self._kernel.ForetellingError as error:
            raise ValueError("a model gave a chance outside [0, 1]") from error
        self._foretold.append(_Foretold(action, chances, [*labels, None]))
        return dict(zip(chances, map(MappingProxyType, chances.values()), strict=True))

    def seen(self, outcome: Hashable) -> float:
        """Score every sealed forecast on what came, and give the surprise of the mixture. ``None`` stands for an
        outcome that was missed: nothing is scored."""
        if not self._kernel.foretelling_waits(self._kept):
            raise ValueError("an outcome can be scored only against a forecast made before it")
        labels = self._foretold[-1].outcomes
        place = -1 if outcome is None else labels.index(outcome) if outcome in labels[:-1] else len(labels) - 1
        try:
            surprise = float(self._kernel.foretelling_seen(self._kept, place))
        except self._kernel.ForetellingError as error:
            raise ValueError("no explanation, not even the open one, allows this observation") from error
        if place == -1:
            self._foretold.pop()
        elif place == len(labels) - 1:
            labels[-1] = outcome
        return surprise

    @property
    def record(self) -> list[Forecast]:
        """What each model foretold and what came, since the record was last taken. A copy: adding to it changes nothing here."""
        rows = iter(self._kernel.foretelling_record(self._kept))
        return [Forecast(self._names[model], self._foretold[at].action,
                         MappingProxyType(self._foretold[at].chances[self._names[model]]), self._foretold[at].outcomes[outcome], score)
                for model, at, outcome, score in zip(rows, rows, rows, self._kernel.foretelling_scores(self._kept), strict=True)]

    def take_record(self) -> list[Forecast]:
        """The record, which then begins anew, so that a long run needs no more memory."""
        self._settled()
        record = self.record
        self._kernel.forget_record(self._kept)
        self._foretold.clear()
        return record

    def propose(self, name: Hashable, model: Model, share: float = 0.5) -> None:
        """Let a new model in with ``share`` of the open explanation's weight; it is scored from now on (88.3)."""
        self._settled()
        if name is OPEN or name in self._models:
            raise ValueError(f"a model named {name!r} is already held")
        try:
            number = self._kernel.enter_model(self._kept, share)
        except self._kernel.ForetellingError as error:
            raise ValueError("a newcomer takes a share of the open weight strictly between nought and one") from error
        self._models[name], self._names[number] = model, name

    def drop(self, name: Hashable) -> Model:
        """Let a model go; its weight goes to the open explanation."""
        self._settled()
        if name not in self._models:
            raise ValueError("only a model that is held can be dropped")
        self._kernel.leave_model(self._kept, self._kernel.foretelling_models(self._kept)[self._held().index(name)])
        return self._models.pop(name)

    def weights(self) -> dict[Hashable, float]:
        """The weight of each model, that of "none of these" under ``OPEN``; they sum to one."""
        return dict(zip(self._held(), self._kernel.foretelling_weights(self._kept), strict=True))

    def best(self) -> Hashable:
        """The model of greatest weight, or ``OPEN``."""
        return self._held()[self._kernel.foretelling_best(self._kept)]

    def unforeseen(self, level: float) -> bool:
        """Whether "none of these" weighs more than ``level``: no model foretells well, so plan again."""
        return bool(self._kernel.foretelling_unforeseen(self._kept, level))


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
        names = source._held()
        self._names = tuple(names)
        probabilities = array("d")
        for action in actions:
            for name in names[1:]:
                chances = source._models[name](action)
                if not chances.keys() <= self._outcomes.keys():
                    raise ValueError("forecast has an outcome outside the declared domain")
                probabilities.extend(chances.get(outcome, 0.) for outcome in outcomes)
        try:
            self._kept = kernel.seal_foretelling(source._kept, len(actions), len(outcomes), probabilities)
        except kernel.ForetellingError as error:
            raise ValueError("forecast probabilities must be in [0, 1]") from error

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
