"""What the ``acting`` kernel asks of a caller whose states, actions and goals are Python objects."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Mapping, Sequence
from typing import Any, ClassVar, Generic, TypeVar

from nca import native

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
T = TypeVar("T")

Model = Callable[[S, A], Mapping[S, float]]


class Asked(Generic[S]):
    """A model for each action, the value of a goal and a state, or of a state alone where there are no goals, and
    the states by the number that the kernel gives each when it first meets it."""

    refusals: ClassVar[dict[str, str]] = {
        "Malformed": "need moves, at least one step left, states that the model leads to, finite nonnegative sureness "
                     "and weights of no less than nought with a positive total",
        "Unbounded": "move values must be finite",
        "Impossible": "no goal weighed gives the moves seen a chance",
        "Exceeded": "there are more states, moves or steps than can be counted"}

    def __init__(self, models: Sequence[Model[S, Any]], actions: Sequence[Any],
                 value: Callable[..., float] | None = None, goals: Sequence[Any] = ()) -> None:
        self.kernel = native.required("acting")
        self.states: list[S] = []
        self.asked = (tuple(models), tuple(actions), value, tuple(goals), {}, self.states)

    def __call__(self, function: Callable[..., T], *arguments: object) -> T:
        """What a function of the kernel answers, or what its refusal means."""
        try:
            return function(*arguments)
        except self.kernel.ActingError as error:
            raise ValueError(self.refusals[error.variant]) from error
