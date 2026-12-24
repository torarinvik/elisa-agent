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
from itertools import chain
from math import inf
from typing import Any, Generic, NoReturn, TypeVar

from nca import native
from nca.held import Held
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


class Horizon(Held, settled=("check", "cost", "depths", "rate", "settle")):
    """The depth to look to in each context. ``cost`` gives what looking to a depth costs, in the units of the
    values; the deepest is looked to in a context for its first ``settle`` choices and every ``check``-th after,
    to keep the losses learned. ``cost`` is asked once for each depth."""

    def __init__(self, depths: Sequence[int], cost: Callable[[int], float], *, rate: float = 0.1,
                 settle: int = 5, check: int = 10) -> None:
        if not depths or not 0.0 < rate <= 1.0 or settle < 1 or check < 1:
            raise ValueError("depths, a rate in (0, 1], and positive settling and checking counts are needed")
        self.depths, self.cost, self.rate, self.settle, self.check = tuple(sorted(depths)), cost, rate, settle, check
        self._learned = _Learned(self)

    def prepare(self, contexts: Sequence[Hashable]) -> HorizonBatch:
        """Snapshot the chosen contexts and depth costs for native batch updates."""
        return HorizonBatch(self, contexts)

    @property
    def deepest(self) -> int:
        return self.depths[-1]

    def resume(self, context: Hashable, made: int, losses: Mapping[int, float] | None = None) -> None:
        """Take over how many choices were made in a context and what each depth lost there."""
        self._learned.resume(context, made, losses or {})

    def state(self, context: Hashable) -> tuple[int, dict[int, float]]:
        """How many choices were made in a context, and the loss learned for each depth that has one."""
        return self._learned.state(context) if context in self._learned.contexts else (0, {})

    def depth(self, context: Hashable) -> int:
        """The depth to look to now in this context."""
        return self._learned.told("choose", context)

    def judged(self, context: Hashable, losses: Mapping[int, float]) -> None:
        """Take in what each depth would have lost, from a deepest look in this context."""
        # A choice that lost so much is worth so much less than one worth nought.
        self._learned.judge(context, DepthAudit(0., {depth: -lost for depth, lost in losses.items()}))


class _Learned:
    """The kernel's losses by context and depth, with the number of each of the host's contexts."""

    def __init__(self, source: Horizon) -> None:
        self.kernel = native.required("horizon")
        self.contexts: dict[Hashable, int] = {}
        self.depths = array("q", dict.fromkeys(source.depths))
        self.columns = {depth: index for index, depth in enumerate(self.depths)}
        self.handle = self.asked("learned_depths", self.depths, array("d", map(source.cost, self.depths)), source.rate,
                                 source.settle, source.check, handle=False)

    def asked(self, function: str, *arguments: object, handle: bool = True) -> Any:
        try:
            return getattr(self.kernel, function)(*(self.handle, *arguments) if handle else arguments)
        except self.kernel.HorizonError as error:
            if error.code == 3:
                raise OverflowError("context visit counter exhausted") from error
            raise ValueError(f"invalid depth configuration, audit or episode: {error}") from error

    def told(self, function: str, context: Hashable, *arguments: object) -> Any:
        """Ask about a context, which gets a number once the kernel has taken it in."""
        number = self.contexts.get(context, len(self.contexts))
        answer = self.asked(function, number, *arguments)
        self.contexts[context] = number
        return answer

    def resume(self, context: Hashable, made: int, losses: Mapping[int, float]) -> None:
        self.told("resume", context, made, _depth_row(losses, self.columns, -1.))

    def judge(self, context: Hashable, audit: DepthAudit) -> None:
        self.told("judged", context, audit.best, _audit_row(audit.choices, self.columns))

    def state(self, context: Hashable) -> tuple[int, dict[int, float]]:
        losses = array("d", bytes(8 * len(self.depths)))
        made = self.asked("state", self.contexts[context], losses)
        return made, {depth: loss for depth, loss in zip(self.depths, losses, strict=True) if loss != -1.}


def _depth_row(numbers: Mapping[int, float], columns: Mapping[int, int], missing: float) -> array[float]:
    """One number for each depth in order."""
    if not numbers.keys() <= columns.keys():
        raise ValueError("audit names a depth outside the installed model")
    return array("d", (numbers.get(depth, missing) for depth in columns))


def _audit_row(choices: Mapping[int, float], columns: Mapping[int, int]) -> array[float]:
    """The values of an audit by depth, negative infinity for a depth that has none."""
    if -inf in choices.values():
        raise ValueError("an audited choice needs a finite value")
    return _depth_row(choices, columns, -inf)


def _audit_pair(row: tuple[Hashable, DepthAudit | None]) -> tuple[Hashable, DepthAudit | None]:
    context, audit = row
    return context, audit


class HorizonBatch:
    """An installed set of contexts with persistent native depth selection state."""

    def __init__(self, source: Horizon, contexts: Sequence[Hashable]) -> None:
        if not contexts or len(set(contexts)) != len(contexts):
            raise ValueError("require nonempty distinct planning contexts")
        self._kernel = native.required("horizon")
        self._contexts = {context: index for index, context in enumerate(contexts)}
        self._depths = array("q", dict.fromkeys(source.depths))
        self._columns = {depth: index for index, depth in enumerate(self._depths)}
        self._costs = array("d", (source.cost(depth) for depth in self._depths))
        self._rate, self._settle, self._check = source.rate, source.settle, source.check
        learned = [source.state(context) for context in contexts]
        self._visits = array("q", (made for made, _ in learned))
        self._losses = array("d", chain.from_iterable(_depth_row(losses, self._columns, -1.) for _, losses in learned))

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
            self._kernel.judge(self._contexts[context], audit.best, _audit_row(audit.choices, self._columns),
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
        kernel = native.required("adaptive")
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
