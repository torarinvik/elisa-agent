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
from math import fsum
from typing import Any, ClassVar, Generic, Literal, TypeVar, overload

from nca import native
from nca.runtime import BudgetExceeded

A = TypeVar("A", bound=Hashable)
O = TypeVar("O", bound=Hashable)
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

    def _configure(self, pairs: Sequence[tuple[Hashable, Hashable]], actions: Sequence[A],
                   leaves: Mapping[tuple[Hashable, Hashable], float], discount: float) -> None:
        kernel = native.load("branching")
        if kernel is None:
            raise RuntimeError("installed contingent planning requires the native branching extension")
        self._kernel = kernel
        self._pairs = {pair: index for index, pair in enumerate(pairs)}
        self._actions = tuple(actions)
        if (not pairs or len(pairs) != len(self._pairs) or not actions
                or leaves.keys() != self._pairs.keys() or not 0.0 < discount <= 1.0):
            raise ValueError("require distinct states, actions, a terminal value for each state and a valid discount")
        self._discount = discount
        self._leaves = array("d", (leaves[pair] for pair in pairs))
        self._targets, self._observations, self._rewards = array("q"), array("q"), array("d")
        self._ends, self._probabilities = array("q"), array("d")

    def _transition(self, world: Hashable, after: Hashable, seen: O, reward: float,
                    outcomes: dict[O, int]) -> None:
        if (world, after) not in self._pairs:
            raise ValueError("transition leaves the installed contingent model")
        self._targets.append(self._pairs[world, after])
        self._observations.append(outcomes.setdefault(seen, len(outcomes)))
        self._rewards.append(reward)

    def __init__(self, pairs: Sequence[tuple[Hashable, Hashable]], actions: Sequence[A], step: Step[A, O],
                 leaves: Mapping[tuple[Hashable, Hashable], float], *, discount: float = 1.0) -> None:
        self._configure(pairs, actions, leaves, discount)
        outcomes: dict[O, int] = {}
        for world, state in pairs:
            for action in actions:
                after, seen, reward = step(world, state, action)
                self._transition(world, after, seen, reward, outcomes)
        self._outcomes = tuple(outcomes)

    @classmethod
    def stochastic(cls, pairs: Sequence[tuple[Hashable, Hashable]], actions: Sequence[A],
                   step: StochasticStep[A, O], leaves: Mapping[tuple[Hashable, Hashable], float], *,
                   discount: float = 1.0) -> ContingentModel[A, O]:
        """Install multiple possible transitions per state and action."""
        model = cls.__new__(cls)
        model._configure(pairs, actions, leaves, discount)
        outcomes: dict[O, int] = {}
        for world, state in pairs:
            for action in actions:
                for transition in step(world, state, action):
                    model._transition(world, transition.after, transition.observation, transition.reward, outcomes)
                    model._probabilities.append(transition.probability)
                model._ends.append(len(model._targets))
        model._outcomes = tuple(outcomes)
        return model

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

    @overload
    def _search(self, operation: Literal["decide", "plan"], belief: Sequence[float], depth: int,
                budget: int) -> dict[str, Any]: ...

    @overload
    def _search(self, operation: Literal["retain"], belief: Sequence[float], depth: int,
                budget: int) -> object: ...

    def _search(self, operation: Literal["decide", "plan", "retain"], belief: Sequence[float], depth: int,
                budget: int) -> object:
        try:
            if self._ends:
                result = getattr(self._kernel, f"stochastic_{operation}")(
                    len(self._actions), len(self._outcomes), self._ends, self._targets, self._observations,
                    self._probabilities, self._rewards, self._leaves, belief, depth, budget, self._discount)
            else:
                result = getattr(self._kernel, operation)(
                    len(self._actions), len(self._outcomes), self._targets, self._observations,
                    self._rewards, self._leaves, belief, depth, budget, self._discount)
        except self._kernel.BranchError as error:
            if error.code == 3:
                raise BudgetExceeded("contingent search budget exhausted") from error
            raise ValueError(f"invalid contingent model, belief or horizon: {error}") from error
        return result

    def decide(self, belief: Belief, depth: int, *, budget: int = 100_000) -> BranchDecision[A]:
        """Compute the best contingent value and first action for a labeled belief."""
        return self.decide_encoded(self._encode(belief), depth, budget=budget)

    def decide_encoded(self, belief: Sequence[float], depth: int, *, budget: int = 100_000) -> BranchDecision[A]:
        """Evaluate a belief vector in the installed state order."""
        result = self._search("decide", belief, depth, budget)
        action = self._actions[result["action"]] if result["action"] >= 0 else None
        return BranchDecision(action, result["worth"], result["steps"])

    def retain(self, belief: Belief, depth: int, *, budget: int = 100_000) -> RetainedPolicy[A, O]:
        """Search once and keep the selected policy in native storage."""
        projection = self._search("retain", self._encode(belief), depth, budget)
        root = self._kernel.retained_decision(projection)
        action = self._actions[root["action"]] if root["action"] >= 0 else None
        decision = BranchDecision(action, root["worth"], root["steps"])
        return RetainedPolicy(self._actions, self._outcomes, decision, self._kernel, projection)

    def plan(self, belief: Belief, depth: int, *, budget: int = 100_000) -> Branch[A, O]:
        """Return the selected action and continuations for all supported observations."""
        return self.plan_encoded(self._encode(belief), depth, budget=budget)

    def plan_encoded(self, belief: Sequence[float], depth: int, *, budget: int = 100_000) -> Branch[A, O]:
        """Return the full policy for a belief vector in the installed state order."""
        result = self._search("plan", belief, depth, budget)
        actions, observations = result["actions"], result["observations"]
        parents, values = result["parents"], result["values"]
        children: list[dict[O, Branch[A, O]]] = [{} for _ in parents]
        for index in reversed(range(len(parents))):
            action = self._actions[actions[index]] if actions[index] >= 0 else None
            branch = Branch(action, values[index], children[index])
            parent = parents[index]
            if parent >= 0:
                children[parent][self._outcomes[observations[index]]] = branch
            else:
                return branch
        raise RuntimeError("native contingent search returned no root")


def outcomes(belief: Belief, action: A, step: Step[A, O]
             ) -> tuple[float, dict[O, tuple[float, dict[tuple[Hashable, Hashable], float]]]]:
    """The reward to expect of an action, and for each outcome its chance and the belief once it is seen."""
    reward, parts = 0.0, dict[O, tuple[float, dict[tuple[Hashable, Hashable], float]]]()
    for (world, state), weight in belief.items():
        if weight <= 0.0:
            continue
        after, seen, paid = step(world, state, action)
        reward += weight * paid
        chance, held = parts.setdefault(seen, (0.0, {}))
        held[(world, after)] = held.get((world, after), 0.0) + weight
        parts[seen] = (chance + weight, held)
    return reward, {seen: (chance, {pair: weight / chance for pair, weight in held.items()})
                    for seen, (chance, held) in parts.items()}


def narrowed(belief: Belief, action: A, seen: O, step: Step[A, O]) -> dict[tuple[Hashable, Hashable], float]:
    """The belief once ``action`` was taken and showed ``seen``: each pair moved on, those that would not have
    shown it dropped; empty where none would."""
    held: dict[tuple[Hashable, Hashable], float] = {}
    for (world, state), weight in belief.items():
        after, shown, _ = step(world, state, action)
        if weight > 0.0 and shown == seen:
            held[(world, after)] = held.get((world, after), 0.0) + weight
    total = fsum(held.values())
    return {pair: weight / total for pair, weight in held.items()} if total > 0.0 else {}


def rollout(belief: Belief, policy: Callable[[Belief], A], step: Step[A, O], steps: int,
            discount: float = 1.0) -> float:
    """What following ``policy`` from a belief is worth over ``steps`` steps (§89.2, 89.8): in each world weighed,
    the policy acts on the belief it would then hold, narrowed by what it sees, so that what it learns on the
    way counts. As the value at a planner's horizon it makes the planner never worse than the policy."""
    total = 0.0
    for (world, state), weight in belief.items():
        if weight <= 0.0:
            continue
        held, here, worth, factor = dict(belief), state, 0.0, 1.0
        for _ in range(steps):
            if not held:
                break
            action = policy(held)
            here, seen, paid = step(world, here, action)
            worth += factor * paid
            factor *= discount
            held = narrowed(held, action, seen, step)
        total += weight * worth
    return total


class Branching(Generic[A, O]):
    """Plans over a belief, each branching on what its actions show. ``budget`` bounds the calls of ``step``;
    ``discount`` weighs what each later step brings, so that of two plans bringing the same the sooner wins."""

    def __init__(self, actions: Sequence[A], step: Step[A, O], leaf: Callable[[Belief], float], *,
                 budget: int = 100_000, discount: float = 1.0) -> None:
        if not actions or budget < 1 or not 0.0 < discount <= 1.0:
            raise ValueError("planning needs actions, a positive budget and a discount in (0, 1]")
        self.actions, self.step, self.leaf, self.budget = tuple(actions), step, leaf, budget
        self.discount = discount
        self.calls = 0
        self._known: dict[tuple[frozenset, int], Branch[A, O]] = {}

    def plan(self, belief: Belief, depth: int) -> Branch[A, O]:
        """The best plan looking ``depth`` steps ahead."""
        if depth < 0:
            raise ValueError("a plan looks ahead by a number of steps")
        key = (frozenset(belief.items()), depth)
        if key in self._known:
            return self._known[key]
        if depth == 0:
            chosen: Branch[A, O] = Branch(None, self.leaf(belief))
        else:
            chosen = Branch(None, float("-inf"))
            for action in self.actions:
                self.calls += sum(1 for weight in belief.values() if weight > 0.0)
                if self.calls > self.budget:
                    raise BudgetExceeded("step-call budget exhausted")
                reward, parts = outcomes(belief, action, self.step)
                then = {seen: self.plan(after, depth - 1) for seen, (_, after) in parts.items()}
                worth = reward + self.discount * fsum(chance * then[seen].worth for seen, (chance, _) in parts.items())
                if worth > chosen.worth:
                    chosen = Branch(action, worth, then)
        self._known[key] = chosen
        return chosen
