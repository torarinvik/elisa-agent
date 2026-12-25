"""Plans that branch on what is seen (THEORY §89.2).

The belief weighs pairs of a world and a state. In each world an action leads from a state to a state, shows an
outcome and pays a reward (``step``). A plan is a tree: an action, then a plan for each outcome that may be seen,
valued by looking ``depth`` steps ahead with ``leaf`` valuing the belief at the horizon, for example by the
``rollout`` of a simple policy, which counts what that policy learns beyond the horizon. A look is an action
that changes no state. A plan that may branch is never worth less than one sequence of actions (89.3). The
worlds, states, actions, outcomes, rewards and the value at the horizon are the caller's.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any, ClassVar, Generic, TypeVar

from nca import native
from nca.held import Held
from nca.runtime import BudgetExceeded

A = TypeVar("A", bound=Hashable)
O = TypeVar("O", bound=Hashable)
T = TypeVar("T")
Belief = Mapping[tuple[Hashable, Hashable], float]
Step = Callable[[Hashable, Hashable, A], tuple[Hashable, O, float]]


@dataclass(frozen=True)
class Branch(Generic[A, O]):
    """What to do now, what it is worth, and what to do after each outcome it may show."""

    action: A | None
    worth: float
    then: Mapping[O, Branch[A, O]] = field(default_factory=dict)


@dataclass(frozen=True)
class BranchDecision(Generic[A]):
    """The first action, its contingent value, and the transitions charged."""

    action: A | None
    worth: float
    steps: int


@dataclass(frozen=True)
class Transition(Generic[O]):
    """One possible successor, emitted observation, reward, and probability."""

    after: Hashable
    observation: O
    reward: float
    probability: float


StochasticStep = Callable[[Hashable, Hashable, A], Iterable[Transition[O]]]


@dataclass(frozen=True, eq=False)
class RetainedPolicy(Generic[A, O]):
    """An owned native projection for one belief and model version."""

    TERMINAL: ClassVar[int] = -1
    UNSUPPORTED: ClassVar[int] = -2
    actions: tuple[A, ...]
    observations: tuple[O, ...]
    decision: BranchDecision[A]
    _kernel: Any = field(repr=False)
    _projection: object = field(repr=False)

    def actions_after(self, observations: Sequence[int], ends: Sequence[int], selected: array[int]) -> None:
        """Follow independent histories from the root into a caller-owned buffer.

        Supply observation indices and exclusive cumulative ends. Each result
        is an action index, TERMINAL at a leaf, or UNSUPPORTED for a missing
        path. Check negative codes before indexing actions. Replan when the
        assumptions of the retained policy no longer hold.
        """
        try:
            self._kernel.actions_after(self._projection, observations, ends, selected)
        except self._kernel.BranchError as error:
            raise ValueError("invalid observation history boundaries or output length") from error


class ContingentModel(Generic[A, O]):
    """A stationary finite model with an additive terminal value."""

    def __init__(self, pairs: Sequence[tuple[Hashable, Hashable]], actions: Sequence[A], step: Step[A, O],
                 leaves: Mapping[tuple[Hashable, Hashable], float], *, discount: float = 1.0) -> None:
        self._install(pairs, actions, step, leaves, discount, noisy=False)

    @classmethod
    def stochastic(cls, pairs: Sequence[tuple[Hashable, Hashable]], actions: Sequence[A],
                   step: StochasticStep[A, O], leaves: Mapping[tuple[Hashable, Hashable], float], *,
                   discount: float = 1.0) -> ContingentModel[A, O]:
        """Install multiple possible transitions per state and action."""
        model = cls.__new__(cls)
        model._install(pairs, actions, step, leaves, discount, noisy=True)
        return model

    def _install(self, pairs: Sequence[tuple[Hashable, Hashable]], actions: Sequence[A],
                 step: Step[A, O] | StochasticStep[A, O], leaves: Mapping[tuple[Hashable, Hashable], float],
                 discount: float, *, noisy: bool) -> None:
        self._kernel = native.required("branching")
        self._pairs = {pair: index for index, pair in enumerate(pairs)}
        self._actions = tuple(actions)
        if len(pairs) != len(self._pairs) or leaves.keys() != self._pairs.keys():
            raise ValueError("a contingent model needs distinct states and a terminal value for each of them")
        self._discount = discount
        self._leaves = array("d", (leaves[pair] for pair in pairs))
        seen: dict[O, int] = {}
        host = (step, tuple(self._pairs), self._actions, self._pairs, seen)
        self._model = self._asked(self._kernel.model, host, len(self._pairs), len(self._actions), noisy, discount,
                                  self._leaves)
        self._outcomes = tuple(seen)
        self._ends: memoryview = self._kernel.ends(self._model)
        self._targets: memoryview = self._kernel.targets(self._model)
        self._observations: memoryview = self._kernel.observations(self._model)
        self._probabilities: memoryview = self._kernel.probabilities(self._model)
        self._rewards: memoryview = self._kernel.rewards(self._model)

    def _asked(self, function: Callable[..., Any], *arguments: object) -> Any:
        """What the kernel answers, its refusals as Python's errors."""
        try:
            return function(*arguments)
        except self._kernel.ContingentError as error:
            if error.variant == "Budget":
                raise BudgetExceeded("contingent search budget exhausted") from error
            if error.variant == "Left":
                raise ValueError("transition leaves the installed contingent model") from error
            raise ValueError(f"invalid contingent model, belief or horizon: {error}") from error

    def _encode(self, belief: Belief) -> array[float]:
        initial = array("d", [0.]) * len(self._pairs)
        self._encode_into(belief, initial, 0)
        return initial

    def _encode_into(self, belief: Belief, output: array[float], offset: int) -> None:
        for pair, weight in belief.items():
            index = self._pairs.get(pair)
            if index is None:
                raise ValueError("belief contains a state outside the installed model")
            output[offset + index] = weight

    def _decision(self, decided: Mapping[str, Any]) -> BranchDecision[A]:
        action = self._actions[decided["action"]] if decided["action"] >= 0 else None
        return BranchDecision(action, decided["worth"], decided["steps"])

    def decide(self, belief: Belief, depth: int, *, budget: int = 100_000) -> BranchDecision[A]:
        """Compute the best contingent value and first action for a labeled belief."""
        return self.decide_encoded(self._encode(belief), depth, budget=budget)

    def decide_encoded(self, belief: Sequence[float], depth: int, *, budget: int = 100_000) -> BranchDecision[A]:
        """Evaluate a belief vector in the installed state order."""
        return self._decision(self._asked(self._kernel.decide, self._model, belief, depth, budget))

    def retain(self, belief: Belief, depth: int, *, budget: int = 100_000) -> RetainedPolicy[A, O]:
        """Search once and keep the selected policy in native storage."""
        policy = self._asked(self._kernel.retain, self._model, self._encode(belief), depth, budget)
        return RetainedPolicy(self._actions, self._outcomes, self._decision(self._kernel.decision(policy)),
                              self._kernel, policy)

    def plan(self, belief: Belief, depth: int, *, budget: int = 100_000) -> Branch[A, O]:
        """Return the selected action and continuations for all supported observations."""
        return self.plan_encoded(self._encode(belief), depth, budget=budget)

    def plan_encoded(self, belief: Sequence[float], depth: int, *, budget: int = 100_000) -> Branch[A, O]:
        """Return the full policy for a belief vector in the installed state order."""
        policy = self._asked(self._kernel.retain, self._model, belief, depth, budget)
        branches: list[Branch[A, O]] = []
        self._asked(self._kernel.tree, policy, Branch, self._actions, self._outcomes, None, branches)
        return branches[-1]


class _Shown:
    """What the ``foresight`` kernel asks of the caller, the numbers it gives the caller's pairs, outcomes and actions,
    and what its refusals mean. A step is asked once for each pair and action."""

    def __init__(self, step: Step[A, O], belief: Callable[[Belief], object] | None, actions: Sequence[A] = ()) -> None:
        self.kernel = native.required("foresight")
        self.asked = (step, belief, {}, [], {}, [], {}, list(actions), None)

    def __call__(self, function: Callable[..., T], *arguments: object) -> T:
        try:
            return function(*arguments)
        except self.kernel.BranchingError as error:
            if error.variant == "Exhausted":
                raise BudgetExceeded("step-call budget exhausted") from error
            raise ValueError("a belief weighs pairs of a world and a state, and a step gives a state, an outcome and a "
                             "reward") from error


def outcomes(belief: Belief, action: A, step: Step[A, O]
             ) -> tuple[float, dict[O, tuple[float, dict[tuple[Hashable, Hashable], float]]]]:
    """The reward to expect of an action, and for each outcome its chance and the belief once it is seen."""
    shown = _Shown(step, None)
    parts: dict[O, tuple[float, dict[tuple[Hashable, Hashable], float]]] = {}
    return shown(shown.kernel.outcomes, shown.asked, belief, action, parts), parts


def narrowed(belief: Belief, action: A, seen: O, step: Step[A, O]) -> dict[tuple[Hashable, Hashable], float]:
    """The belief once ``action`` was taken and showed ``seen``: each pair moved on, those that would not have
    shown it dropped; empty where none would."""
    shown = _Shown(step, None)
    left: dict[tuple[Hashable, Hashable], float] = {}
    shown(shown.kernel.narrowed, shown.asked, belief, action, seen, left)
    return left


def rollout(belief: Belief, policy: Callable[[Belief], A], step: Step[A, O], steps: int,
            discount: float = 1.0) -> float:
    """What following ``policy`` from a belief is worth over ``steps`` steps (§89.2, 89.8): in each world weighed,
    the policy acts on the belief it would then hold, narrowed by what it sees, so that what it learns on the
    way counts. As the value at a planner's horizon it makes the planner never worse than the policy."""
    shown = _Shown(step, policy)
    return shown(shown.kernel.followed, shown.asked, belief, steps, discount)


class Branching(Held, Generic[A, O], settled=("actions", "budget", "discount", "leaf", "step")):
    """Plans over a belief, each branching on what its actions show. ``budget`` bounds the pairs that the actions tried
    weigh, for each of which ``step`` is asked unless it was before; ``discount`` weighs what each later step brings, so
    that of two plans bringing the same the sooner wins."""

    def __init__(self, actions: Sequence[A], step: Step[A, O], leaf: Callable[[Belief], float], *,
                 budget: int = 100_000, discount: float = 1.0) -> None:
        if not actions or budget < 1 or not 0.0 < discount <= 1.0:
            raise ValueError("planning needs actions, a positive budget and a discount in (0, 1]")
        self.actions, self.step, self.leaf, self.budget = tuple(actions), step, leaf, budget
        self.discount = discount
        self._shown = _Shown(step, leaf, self.actions)
        self._branches = self._shown(self._shown.kernel.branches, len(self.actions), budget, discount)

    @property
    def calls(self) -> int:
        """The pairs that the actions tried have weighed so far."""
        return self._shown.kernel.calls(self._branches)

    def plan(self, belief: Belief, depth: int) -> Branch[A, O]:
        """The best plan looking ``depth`` steps ahead."""
        if depth < 0:
            raise ValueError("a plan looks ahead by a number of steps")
        plans: list[Branch[A, O]] = []
        self._shown(self._shown.kernel.planned, self._branches, self._shown.asked, Branch, belief, depth, plans)
        return plans[-1]
