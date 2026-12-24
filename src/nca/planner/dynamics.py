"""Bounded goal-directed planning over contributor-supplied predictions."""

from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass
from typing import Generic, TypeVar

from nca import native
from nca.held import Held
from nca.runtime import BudgetExceeded, UnresolvedRequest

S = TypeVar("S")
A = TypeVar("A")
T = TypeVar("T")


@dataclass(frozen=True, slots=True)
class PlannedAction(Generic[A]):
    """An action and the observable state key from which it was planned."""

    state_key: Hashable
    action: A


def _check_bounds(max_calls: int, max_states: int) -> None:
    if type(max_calls) is not int or max_calls < 0 or type(max_states) is not int or max_states < 1:
        raise ValueError("nonnegative calls and positive retained states required")


class Predictions(Generic[S, A]):
    """What the ``wayfinding`` kernel asks of the caller, the numbers it gives the keys of the states met, and what its
    refusals mean."""

    def __init__(self, goal: Callable[[S], bool], actions: Sequence[A], predict: Callable[[S, A], S],
                 key: Callable[[S], Hashable]) -> None:
        self.kernel = native.required("wayfinding")
        self.asked = (predict, goal, key, UnresolvedRequest, tuple(actions), {}, [], [], None)

    def __call__(self, function: Callable[..., T], *arguments: object) -> T:
        try:
            return function(*arguments)
        except self.kernel.WayError as error:
            if error.variant == "CallsSpent":
                raise BudgetExceeded("prediction-call budget exhausted") from error
            if error.variant == "StatesSpent":
                raise BudgetExceeded("retained-state budget exhausted") from error
            raise ValueError("a number is out of range") from error


def plan_actions(initial: S, goal: Callable[[S], bool], actions: Sequence[A],
                 predict: Callable[[S, A], S], *, key: Callable[[S], Hashable],
                 max_calls: int, max_states: int) -> tuple[A, ...] | None:
    """Find a shortest supported plan, or refuse within explicit resource bounds.

    State identities must be faithful for the supplied stationary model and
    goal. Unknown predictions raise UnresolvedRequest and create no edge.
    Budget exhaustion raises BudgetExceeded, rather than proving no plan.
    This function assigns no confidence to a model or its selected trajectory.
    """
    _check_bounds(max_calls, max_states)
    predictions, path = Predictions(goal, actions, predict, key), list[A]()
    found = predictions(predictions.kernel.shortest, predictions.asked, initial, max_calls, max_states, path)
    return tuple(path) if found else None


class PlanFollower(Held, Generic[S, A], decided=("invalidate",)):
    """Reuse a supported shortest path while observations match its predicted state keys.

    Bind one goal, ordered action set, stationary predictor and faithful key
    function per follower. Invalidate after changing the goal or model.
    Each new search has its own call and state limits.
    """

    def __init__(self, goal: Callable[[S], bool], actions: Sequence[A], predict: Callable[[S, A], S], *,
                 key: Callable[[S], Hashable], max_calls: int, max_states: int) -> None:
        _check_bounds(max_calls, max_states)
        self._max_calls, self._max_states = max_calls, max_states
        self._predictions = Predictions(goal, actions, predict, key)
        self._way = self._predictions.kernel.followed_way()

    def invalidate(self) -> None:
        self._predictions.kernel.invalidate(self._way)

    def match(self, observed: S) -> PlannedAction[A] | None:
        """Check a retained step without making prediction calls. Discard a mismatched plan."""
        step: list = []
        self._predictions(self._predictions.kernel.matched, self._way, self._predictions.asked, observed, step)
        return PlannedAction(*step) if step else None

    def propose(self, observed: S) -> PlannedAction[A] | None:
        """Return the next proposal, or None at the goal. An unsupported path raises UnresolvedRequest."""
        step: list = []
        outcome = self._predictions(self._predictions.kernel.proposed, self._way, self._predictions.asked, observed,
                                    self._max_calls, self._max_states, step)
        if outcome == 2:
            raise UnresolvedRequest("no supported path to the goal")
        return PlannedAction(*step) if step else None
