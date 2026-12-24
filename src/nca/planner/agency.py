"""Meaningful choice, for oneself and for others (THEORY §90).

An entity acts for some steps. What it may come to want is a set of weighed goals, each valuing the state it
ends in. Three models say where its actions lead: the world as it is with others not acting, the world as it is
with others acting, and the world as the entity believes it to be. ``meaningful_choice`` splits what the entity
can make of its choices into five parts (90.1): how many states it can reach, the best of them for each goal,
what it can secure with its own moves, what it secures acting on its belief, and what is left of that with
others acting. The meaningful choice is the last of these over not choosing.

``floored`` chooses among actions that change several entities' choices: the one of greatest total that leaves
each at or above its floor (90.4). ``priced`` gives the floors a price, so that the value of information can
weigh actions world by world (90.5, 90.3); ``least_price`` is the bound above which a price chooses as the
floors do. The entities, states, actions, goals and models are the caller's.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Generic, TypeVar

from nca import native
from nca.held import Held
from nca.planner.asked import Asked, Model

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
G = TypeVar("G", bound=Hashable)
E = TypeVar("E", bound=Hashable)


def reachable(start: S, actions: Iterable[A], model: Model[S, A], steps: int) -> frozenset[S]:
    """The states reachable with a positive chance after exactly ``steps`` steps."""
    moves = tuple(actions)
    asked = Asked[S]((model,) * len(moves), moves)
    return frozenset(map(asked.states.__getitem__, asked(asked.kernel.reached, asked.asked, len(moves), start, steps)))


class Plans(Held, Generic[S, A], settled=("actions", "along", "model", "value"), decided=("worth", "worth_of")):
    """The most a value can be expected to reach in a model with some steps left, and the action that reaches
    it, the first of those that tie; worked out for the states asked about, and kept, as are the caller's answers.
    The value is that of the last state or, ``along``, the sum over every state reached, so that sooner is better."""

    def __init__(self, actions: Sequence[A], model: Model[S, A], value: Callable[[S], float], *,
                 along: bool = False) -> None:
        self.actions, self.model, self.value, self.along = tuple(actions), model, value, along
        self._asked = Asked[S]((model,) * len(self.actions), self.actions, value)
        self._plans = self._asked(self._asked.kernel.value_plans, len(self.actions), along)

    def worth_of(self, state: S, action: A, left: int) -> float:
        """What taking ``action`` from ``state`` with ``left`` steps to go, and acting best after, is worth."""
        worths = array("d", bytes(8 * len(self.actions)))
        place = self.actions.index(action)
        self._asked(self._asked.kernel.move_worths, self._plans, self._asked.asked, state, left, worths)
        return worths[place]

    def worth(self, state: S, left: int) -> float:
        """What acting best from ``state`` with ``left`` steps to go is worth."""
        return self._asked(self._asked.kernel.best_worth, self._plans, self._asked.asked, state, left)

    def action(self, state: S, left: int) -> A:
        """The best action from ``state`` with ``left`` steps to go (at least one)."""
        return self.actions[self._asked(self._asked.kernel.best_move, self._plans, self._asked.asked, state, left)]


@dataclass(frozen=True)
class Choice:
    """The five parts of a choice (90.1), each but the count a mean over the goals, and not choosing."""

    count: float
    best: float
    reach: float
    understood: float
    free: float
    default: float

    @property
    def meaningful(self) -> float:
        """What being able to choose is worth over not choosing: ``free`` less ``default``."""
        return self.free - self.default


@dataclass
class _TransitionBuffers:
    ends: array[int]
    targets: array[int]
    chances: array[float]

    def publish(self, ends: memoryview, targets: memoryview, chances: memoryview) -> bool:
        """Copy one complete graph in native byte order without boxing its edges."""
        self.ends.frombytes(ends.cast("B"))
        self.targets.frombytes(targets.cast("B"))
        self.chances.frombytes(chances.cast("B"))
        return True


class ChoiceModel(Generic[S, A]):
    """A finite snapshot of three worlds for evaluating terminal-value choices in Elisa."""

    def __init__(self, states: Iterable[S], actions: Sequence[A], goals: Mapping[G, float],
                 value: Callable[[G, S], float], *, alone: Model[S, A], among: Model[S, A],
                 held: Model[S, A], default: A) -> None:
        kernel = native.required("planning")
        self._kernel = kernel
        self._states = {state: index for index, state in enumerate(dict.fromkeys(states))}
        moves = tuple(dict.fromkeys(actions))
        if not self._states or not moves or not goals:
            raise ValueError("need states, actions and goals")
        columns = tuple(dict.fromkeys((*moves, default)))
        self._actions, self._width, self._default = len(moves), len(columns), columns.index(default)
        rows = _TransitionBuffers(array("q"), array("q"), array("d"))
        ordered = tuple(self._states)
        for model in (alone, among, held):
            if not kernel.fixed_transitions(ordered, columns, model, self._states, len(rows.targets), rows.publish):
                raise ValueError("transition reaches a state outside the model")
        self._ends, self._targets, self._chances = rows.ends, rows.targets, rows.chances
        self._values = array("d", [0.]) * (len(self._states) * len(goals))
        if not kernel.choice_values(ordered, tuple(goals), value, self._values):
            raise ValueError("invalid choice valuation dimensions")
        self._weights = array("d", goals.values())

    def evaluate(self, start: S, steps: int) -> Choice:
        """Evaluate reachability, model-optimal policies, and their world-specific returns."""
        try:
            result = self._kernel.meaningful_choice(
                self._actions, self._width, self._ends, self._targets, self._chances, self._values,
                self._weights, self._states[start], steps, self._default)
        except self._kernel.PlanningError as error:
            raise ValueError(f"invalid meaningful choice model or request: {error}") from error
        return Choice(*result)


def meaningful_choice(start: S, actions: Sequence[A], goals: Mapping[G, float], value: Callable[[G, S], float],
                      steps: int, *, alone: Model[S, A], among: Model[S, A], held: Model[S, A],
                      default: A) -> Choice:
    """The parts of an entity's choice from ``start`` over ``steps`` steps (90.1). ``alone`` is the world as it
    is with others not acting, ``among`` with others acting, ``held`` as the entity believes it; ``default``
    is what the entity does at every step if it does not choose."""
    if steps < 1:
        raise ValueError("a choice takes at least one step")
    moves = (*actions, default)
    asked = Asked[S]((alone,) * len(moves) + (among,) * len(moves) + (held,) * len(moves), moves * 3, value,
                      tuple(goals))
    parts = array("d", bytes(8 * 6))
    asked(asked.kernel.measure_choice, asked.asked, len(moves) - 1, len(moves) - 1, start, steps,
          array("d", goals.values()), parts)
    return Choice(*parts)


def shortfall(levels: Mapping[E, float], floors: Mapping[E, float], slack: float = 1e-9) -> float:
    """How far, in all, the levels fall below the floors, not counting falls within ``slack``."""
    return native.required("acting").shortfall(levels, floors, slack)


def floored(options: Mapping[A, Mapping[E, float]], floors: Mapping[E, float], slack: float = 1e-9) -> A:
    """Of the actions that keep every entity at or above its floor, the one of greatest total; where none does,
    the one of least shortfall, then of greatest total (90.4). The first of those that tie."""
    if not options:
        raise ValueError("there is nothing to choose from")
    return tuple(options)[native.required("acting").floored(tuple(options.values()), floors, slack)]


def priced(levels: Mapping[E, float], floors: Mapping[E, float], price: float, slack: float = 1e-9) -> float:
    """The total less ``price`` for each unit of shortfall (90.5)."""
    return native.required("acting").priced(levels, floors, price, slack)


def least_price(options: Mapping[A, Mapping[E, float]], floors: Mapping[E, float], slack: float = 1e-9) -> float:
    """The price above which ``priced`` chooses as ``floored`` does among ``options`` where one keeps every
    floor (90.5): the spread of the totals over the least shortfall; nought where no action misses a floor."""
    return native.required("acting").least_price(tuple(options.values()), floors, slack)
