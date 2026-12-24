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

from array import array
from collections.abc import Callable, Hashable, Mapping
from dataclasses import dataclass
from typing import Any, Protocol

from nca.held import Held
from nca.native import required


class Explanation(Protocol):
    """Something that says how likely each observation was, and may move on between them."""

    def predict(self, action: object = None, dt: float = 1.0) -> None:
        """Move on, after ``action`` and over ``dt``."""

    def correct(self, observation: object) -> float:
        """Take in an observation, or ``None`` where there was none, and give the log of its likelihood."""


class _Open:
    def __reduce__(self) -> str:
        # There is one, also after a copy or in another process.
        return "OPEN"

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


class Explanations(Held, decided=("best", "drop")):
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
        self.open = open
        self._room, self._share = room, share
        self.named: dict[Hashable, Explanation] = dict(named or {})
        self._kernel = required("stats")
        if prior is None:
            self._weighed = self._kernel.open_even_explanations(len(self.named), start, share, room or 0)
        else:
            unfit = "a prior gives each named explanation a weight, together below one"
            if set(prior) != set(self.named):
                raise ValueError(unfit)
            try:
                self._weighed = self._kernel.open_explanations(array("d", map(prior.__getitem__, self.named)), share, room or 0)
            except self._kernel.ExplanationError:
                raise ValueError(unfit) from None
        # The kernel numbers explanations in the order they come, the open one nought, and never gives a number twice.
        self._names: dict[int, Hashable] = dict(enumerate((OPEN, *self.named)))

    def __getstate__(self) -> dict[str, Any]:
        return vars(self) | {"_kernel": None, "_weighed": bytes(self._kernel.explanations_saved(self._weighed))}

    def __setstate__(self, state: dict[str, Any]) -> None:
        self.__dict__.update(state, _kernel=required("stats"))
        try:
            self._weighed = self._kernel.explanations_opened(state["_weighed"])
        except self._kernel.ExplanationError as error:
            raise ValueError("the saved explanations are damaged") from error

    @property
    def room(self) -> int | None:
        """The most named explanations kept."""
        return self._room

    @property
    def share(self) -> float:
        """The share of each weight spread over the others before each observation."""
        return self._share

    @property
    def observed(self) -> int:
        """How many observations the weights were revised by."""
        return int(self._kernel.explanations_observed(self._weighed))

    @property
    def surprise(self) -> float:
        """How much the last observation surprised, nought where there was none."""
        return float(self._kernel.explanations_surprise(self._weighed))

    @property
    def revisions(self) -> list[Revision]:
        """Every time the explanation of greatest weight changed with an observation. A copy: adding to it changes nothing here."""
        rows = iter(self._kernel.explanation_revisions(self._weighed))
        return [Revision(at, self._names[before], self._names[after]) for at, before, after in zip(rows, rows, rows, strict=True)]

    def _held(self) -> list[Hashable]:
        return list(map(self._names.__getitem__, self._kernel.explanation_numbers(self._weighed)))

    def weights(self) -> dict[Hashable, float]:
        """The weight of each explanation, the open one under ``OPEN``; they sum to one."""
        return dict(zip(self._held(), self._kernel.explanation_weights(self._weighed), strict=True))

    def log_weights(self) -> dict[Hashable, float]:
        """The log of each weight, which tells apart weights too small for a float."""
        return dict(zip(self._held(), self._kernel.explanation_logs(self._weighed), strict=True))

    def weight(self, name: Hashable) -> float:
        """The weight of one explanation; nought for a name not held."""
        return self.weights().get(name, 0.0)

    def best(self) -> Hashable:
        """The explanation of greatest weight, the open one where it is."""
        return self._held()[self._kernel.explanation_best(self._weighed)]

    def wanted(self, level: float) -> bool:
        """Whether the open explanation weighs more than ``level``: a new explanation is wanted (88.2)."""
        return self.weight(OPEN) > level

    def predict(self, action: object = None, dt: float = 1.0) -> None:
        """Move every named explanation on, and spread the share."""
        for explanation in self.named.values():
            explanation.predict(action, dt)
        self._kernel.explanations_spread(self._weighed)

    def observe(self, observation: object) -> float:
        """Revise the weights by an observation and give its surprise; a missing one moves no weight."""
        said = [explanation.correct(observation) for explanation in self.named.values()]
        if observation is None:
            self._kernel.explanations_miss(self._weighed)
            return 0.0
        broad = self.open(observation) if callable(self.open) else self.open
        try:
            return float(self._kernel.explanations_observe(self._weighed, array("d", [broad, *said])))
        except self._kernel.ExplanationError:
            raise ValueError("no explanation, not even the open one, allows this observation") from None

    def propose(self, name: Hashable, explanation: Explanation, share: float = 0.5) -> None:
        """Let a newcomer in with ``share`` of the open explanation's weight; it is scored from now on (88.3)."""
        if name is OPEN or name in self.named:
            raise ValueError(f"an explanation named {name!r} is already held")
        if not 0.0 < share < 1.0:
            raise ValueError("a newcomer takes a share of the open weight strictly between nought and one")
        number, dropped = self._kernel.explanations_propose(self._weighed, share)
        if dropped >= 0:
            del self.named[self._names[dropped]]
        self.named[name], self._names[number] = explanation, name

    def drop(self, name: Hashable) -> Explanation:
        """Let a named explanation go; its weight goes to the open one."""
        if name is OPEN or name not in self.named:
            raise ValueError("only a named explanation that is held can be dropped")
        number = self._kernel.explanation_numbers(self._weighed)[self._held().index(name)]
        self._kernel.explanations_drop(self._weighed, number)
        return self.named.pop(name)
