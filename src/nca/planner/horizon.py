"""How far to look ahead, by context (THEORY §89.5).

Looking deeper costs search; acting on a shallower look may choose worse. Each time the deepest look is made in
a context, the choice each shallower depth would have made is valued by the deepest look, and the loss is kept
as a running mean for that depth in that context (``hindsight``). Otherwise the depth whose loss and cost
together are least is looked to: nought, a reflex, where nothing deeper has helped there. The objective is not
touched: the caller values every depth by the same measure. Contexts, depths and costs are the caller's.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from math import inf
from typing import Generic, NoReturn, TypeVar

from nca import native
from nca.planner.branching import Belief, ContingentModel
from nca.runtime import BudgetExceeded

A = Hashable
Action = TypeVar("Action", bound=Hashable)
Observation = TypeVar("Observation", bound=Hashable)


def hindsight(choices: Mapping[int, A], deepest: Mapping[A, float]) -> dict[int, float]:
    """For each depth, how much less its choice is worth than the best, both valued by the deepest look."""
    top = max(deepest.values())
    return {depth: top - deepest[action] for depth, action in choices.items()}


@dataclass(frozen=True)
class DepthAudit:
    """The best deep value and the deep values of the actions selected at each depth."""

    best: float
    choices: Mapping[int, float]


class Horizon:
    """The depth to look to in each context. ``cost`` gives what looking to a depth costs, in the units of the
    values; the deepest is looked to in a context for its first ``settle`` choices and every ``check``-th after,
    to keep the losses learned."""

    def __init__(self, depths: Sequence[int], cost: Callable[[int], float], *, rate: float = 0.1,
                 settle: int = 5, check: int = 10) -> None:
        if not depths or not 0.0 < rate <= 1.0 or settle < 1 or check < 1:
            raise ValueError("depths, a rate in (0, 1], and positive settling and checking counts are needed")
        self.depths, self.cost, self.rate, self.settle, self.check = sorted(depths), cost, rate, settle, check
        self.loss: dict[tuple[Hashable, int], float] = {}
        self.made: dict[Hashable, int] = {}

    def prepare(self, contexts: Sequence[Hashable]) -> HorizonBatch:
        """Snapshot the chosen contexts and depth costs for native batch updates."""
        return HorizonBatch(self, contexts)

    @property
    def deepest(self) -> int:
        return self.depths[-1]

    def depth(self, context: Hashable) -> int:
        """The depth to look to now in this context."""
        made = self.made.get(context, 0)
        self.made[context] = made + 1
        if made < self.settle or made % self.check == 0:
            return self.deepest
        return min(self.depths, key=lambda depth: self.loss.get((context, depth), inf) + self.cost(depth))

    def judged(self, context: Hashable, losses: Mapping[int, float]) -> None:
        """Take in what each depth would have lost, from a deepest look in this context."""
        for depth, lost in losses.items():
            held = self.loss.get((context, depth))
            self.loss[(context, depth)] = lost if held is None else held + self.rate * (lost - held)


def _audit_pair(row: tuple[Hashable, DepthAudit | None]) -> tuple[Hashable, DepthAudit | None]:
    context, audit = row
    return context, audit


class HorizonBatch:
    """An installed set of contexts with persistent native depth selection state."""

    def __init__(self, source: Horizon, contexts: Sequence[Hashable]) -> None:
        kernel = native.load("horizon")
        if kernel is None:
            raise RuntimeError("batch depth selection requires the native horizon extension")
        if not contexts or len(set(contexts)) != len(contexts):
            raise ValueError("require nonempty distinct planning contexts")
        self._kernel = kernel
        self._contexts = {context: index for index, context in enumerate(contexts)}
        self._depths = array("q", dict.fromkeys(source.depths))
        self._columns = {depth: index for index, depth in enumerate(self._depths)}
        self._costs = array("d", (source.cost(depth) for depth in self._depths))
        self._rate, self._settle, self._check = source.rate, source.settle, source.check
        self._visits = array("q", (source.made.get(context, 0) for context in contexts))
        self._losses = array("d", (source.loss.get((context, depth), -1.)
                                  for context in contexts for depth in self._depths))

    def _audit_values(self, audit: DepthAudit) -> list[float]:
        row = [-inf] * len(self._depths)
        for depth, value in audit.choices.items():
            if depth not in self._columns:
                raise ValueError("audit names a depth outside the installed model")
            if value == -inf:
                raise ValueError("an audited choice needs a finite value")
            row[self._columns[depth]] = value
        return row

    def run(self, episode: Iterable[tuple[Hashable, DepthAudit | None]]) -> array[int]:
        """Select each depth and assimilate its optional audit before selecting the next."""
        return self._apply(*self._pack(episode))

    def prepare_episode(self, episode: Iterable[tuple[Hashable, DepthAudit | None]]) -> Callable[[], array[int]]:
        """Snapshot labeled inputs for repeated execution on this batch.

        Each call uses current visits and losses, updates them, and returns a
        fresh depth array. Changes to the source episode require a new snapshot.
        Numeric validity is checked on execution, as for run_encoded.
        """
        packed, size = self._pack(episode)

        def replay() -> array[int]:
            return self._apply(packed, size)

        return replay

    def _pack(self, episode: Iterable[tuple[Hashable, DepthAudit | None]]) -> tuple[object, int]:
        try:
            packed = self._kernel.pack_episode(iter(episode), tuple, _audit_pair, self._contexts,
                                               self._columns, None, "best", "choices")
            return packed, self._kernel.episode_size(packed)
        except self._kernel.HorizonError as error:
            self._raise(error)

    def _apply(self, packed: object, size: int) -> array[int]:
        selected = array("q", [0]) * size
        try:
            self._kernel.run_packed(packed, self._depths, self._costs, self._rate, self._settle,
                                    self._check, self._visits, self._losses, selected)
        except self._kernel.HorizonError as error:
            self._raise(error)
        return selected

    @staticmethod
    def _raise(error: Exception) -> NoReturn:
        if getattr(error, "code", None) == 3:
            raise OverflowError("context visit counter exhausted") from error
        raise ValueError(f"invalid depth configuration or episode: {error}") from error

    def run_encoded(self, contexts: Sequence[int], audit_steps: Sequence[int], best: Sequence[float],
                    values: Sequence[float], selected: array[int]) -> None:
        """Run context codes and indexed audits into a caller-owned depth buffer.

        The values are ordered by audit and then by increasing depth.
        Negative infinity marks an unvalued depth.
        """
        try:
            self._kernel.run(self._depths, self._costs, self._rate, self._settle, self._check,
                             contexts, audit_steps, best, values, self._visits, self._losses, selected)
        except self._kernel.HorizonError as error:
            self._raise(error)

    def judge(self, context: Hashable, audit: DepthAudit) -> None:
        """Assimilate an audit received after selection without recording another visit."""
        if context not in self._contexts:
            raise ValueError("unknown planning context")
        try:
            self._kernel.judge(self._contexts[context], audit.best, self._audit_values(audit),
                               self._rate, self._losses)
        except self._kernel.HorizonError as error:
            raise ValueError(f"invalid depth audit: {error}") from error

    def state(self, context: Hashable) -> tuple[int, dict[int, float]]:
        """Return the visit count and currently learned losses in a context."""
        index = self._contexts[context]
        start = index * len(self._depths)
        row = self._losses[start:start + len(self._depths)]
        return self._visits[index], {depth: loss for depth, loss in zip(self._depths, row, strict=True) if loss >= 0.}


@dataclass(frozen=True)
class AdaptiveDecisions(Generic[Action]):
    """Numerical results of a sequence of adaptive planning visits."""

    action_codes: Sequence[int]
    depths: Sequence[int]
    values: Sequence[float]
    steps: Sequence[int]
    action_labels: Sequence[Action]

    def action(self, index: int) -> Action:
        return self.action_labels[self.action_codes[index]]


@dataclass(frozen=True)
class AdaptiveSimulation(Generic[Action, Observation]):
    """Actions and realized observations from a simulated episode."""

    decisions: AdaptiveDecisions[Action]
    observation_codes: Sequence[int]
    rewards: Sequence[float]
    last_state: tuple[Hashable, Hashable]
    final_belief: Sequence[float]
    state_labels: Sequence[tuple[Hashable, Hashable]]
    observation_labels: Sequence[Observation]

    def observation(self, index: int) -> Observation:
        return self.observation_labels[self.observation_codes[index]]

    def belief(self) -> dict[tuple[Hashable, Hashable], float]:
        """Decode the final belief in the installed state order."""
        return {state: mass for state, mass in zip(self.state_labels, self.final_belief, strict=True) if mass > 0.}


class AdaptivePlanner(Generic[Action, Observation]):
    """Run native horizon selection, contingent search and deep audits together."""

    def __init__(self, horizons: HorizonBatch, model: ContingentModel[Action, Observation], *,
                 reflex: Action) -> None:
        kernel = native.load("adaptive")
        if kernel is None:
            raise RuntimeError("adaptive contingent planning requires the native adaptive extension")
        self._kernel = kernel
        self._horizons, self._model = horizons, model
        self._reflex = model._actions.index(reflex)
        self._states = tuple(model._pairs)

    @staticmethod
    def _raise(error: BaseException) -> NoReturn:
        code = getattr(error, "code", None)
        if code == 2:
            raise BudgetExceeded("adaptive contingent search budget exhausted") from error
        if code == 3:
            raise OverflowError("context visit counter exhausted") from error
        raise ValueError(f"invalid adaptive model or episode: {error}") from error

    def run(self, episode: Iterable[tuple[Hashable, Belief]], *, budget: int = 100_000) -> AdaptiveDecisions[Action]:
        """Plan from successive labeled beliefs and learn from deepest searches."""
        contexts = array("q")
        beliefs = array("d")
        blank = array("d", [0.]) * len(self._model._pairs)
        for context, belief in episode:
            if context not in self._horizons._contexts:
                raise ValueError("unknown planning context")
            contexts.append(self._horizons._contexts[context])
            offset = len(beliefs)
            beliefs.extend(blank)
            self._model._encode_into(belief, beliefs, offset)
        return self.run_encoded(contexts, beliefs, budget=budget)

    def run_encoded(self, contexts: Sequence[int], beliefs: Sequence[float], *,
                    budget: int = 100_000) -> AdaptiveDecisions[Action]:
        """Plan from flat belief rows with one shared transition budget per visit."""
        horizon, model = self._horizons, self._model
        try:
            result = self._kernel.run(
                horizon._depths, horizon._costs, horizon._rate, horizon._settle, horizon._check,
                contexts, beliefs, horizon._visits, horizon._losses, self._reflex, budget,
                len(model._actions), len(model._outcomes), model._ends, model._targets, model._observations,
                model._probabilities, model._rewards, model._leaves, model._discount)
        except self._kernel.AdaptiveError as error:
            self._raise(error)
        return AdaptiveDecisions(result["actions"], result["depths"], result["values"], result["steps"], model._actions)

    def simulate(self, contexts: Iterable[Hashable], belief: Belief, actual: tuple[Hashable, Hashable], *,
                 draws: Sequence[float] = (), budget: int = 100_000) -> AdaptiveSimulation[Action, Observation]:
        """Plan, act in the installed model and condition on each realized observation."""
        try:
            codes = array("q", map(self._horizons._contexts.__getitem__, contexts))
            state = self._model._pairs[actual]
        except KeyError as error:
            raise ValueError("unknown planning context or hidden state") from error
        return self.simulate_encoded(codes, self._model._encode(belief), state, draws=draws, budget=budget)

    def simulate_encoded(self, contexts: Sequence[int], belief: Sequence[float], actual: int, *,
                         draws: Sequence[float] = (), budget: int = 100_000) -> AdaptiveSimulation[Action, Observation]:
        """Simulate from numeric inputs, using one draw per stochastic visit."""
        horizon, model = self._horizons, self._model
        try:
            result = self._kernel.simulate(
                horizon._depths, horizon._costs, horizon._rate, horizon._settle, horizon._check,
                contexts, belief, actual, draws, horizon._visits, horizon._losses, self._reflex, budget,
                len(model._actions), len(model._outcomes), model._ends, model._targets, model._observations,
                model._probabilities, model._rewards, model._leaves, model._discount)
        except self._kernel.AdaptiveError as error:
            self._raise(error)
        decisions = AdaptiveDecisions(result["actions"], result["depths"], result["values"], result["steps"],
                                      model._actions)
        return AdaptiveSimulation(decisions, result["observations"], result["rewards"],
                                  self._states[result["last_state"]], result["final_belief"], self._states,
                                  model._outcomes)
