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
from math import fsum, log
from typing import Generic, TypeVar

from nca import native

S = TypeVar("S", bound=Hashable)
A = TypeVar("A", bound=Hashable)
G = TypeVar("G", bound=Hashable)
E = TypeVar("E", bound=Hashable)

Model = Callable[[S, A], Mapping[S, float]]


def reachable(start: S, actions: Iterable[A], model: Model[S, A], steps: int) -> frozenset[S]:
    """The states reachable with a positive chance after exactly ``steps`` steps."""
    moves = tuple(actions)
    here = {start}
    for _ in range(steps):
        here = {after for state in here for action in moves
                for after, chance in model(state, action).items() if chance > 0.0}
    return frozenset(here)


class Plans(Generic[S, A]):
    """The most a value can be expected to reach in a model with some steps left, and the action that reaches
    it, the first of those that tie; worked out for the states asked about, and kept. The value is that of the
    last state or, ``along``, the sum over every state reached, so that sooner is better."""

    def __init__(self, actions: Sequence[A], model: Model[S, A], value: Callable[[S], float], *,
                 along: bool = False) -> None:
        self.actions, self.model, self.value, self.along = tuple(actions), model, value, along
        self._best: dict[tuple[S, int], tuple[float, A]] = {}

    def worth_of(self, state: S, action: A, left: int) -> float:
        """What taking ``action`` from ``state`` with ``left`` steps to go, and acting best after, is worth."""
        return fsum(chance * ((self.value(after) if self.along else 0.0) + self.worth(after, left - 1))
                    for after, chance in self.model(state, action).items())

    def _solve(self, state: S, left: int) -> tuple[float, A]:
        key = (state, left)
        if key not in self._best:
            self._best[key] = max(((self.worth_of(state, action, left), action) for action in self.actions),
                                  key=lambda pair: pair[0])
        return self._best[key]

    def worth(self, state: S, left: int) -> float:
        """What acting best from ``state`` with ``left`` steps to go is worth."""
        if left == 0:
            return 0.0 if self.along else self.value(state)
        return self._solve(state, left)[0]

    def action(self, state: S, left: int) -> A:
        """The best action from ``state`` with ``left`` steps to go (at least one)."""
        return self._solve(state, left)[1]


def judged(start: S, choose: Callable[[S, int], A], model: Model[S, A], value: Callable[[S], float],
           steps: int) -> float:
    """What following ``choose`` (state, steps left) from ``start`` for ``steps`` steps is worth in ``model``."""
    kept: dict[tuple[S, int], float] = {}

    def worth(state: S, left: int) -> float:
        if left == 0:
            return value(state)
        if (state, left) not in kept:
            action = choose(state, left)
            kept[(state, left)] = fsum(chance * worth(after, left - 1)
                                       for after, chance in model(state, action).items())
        return kept[(state, left)]

    return worth(start, steps)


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
        kernel = native.load("planning")
        if kernel is None:
            raise RuntimeError("installed choice models require the native planning extension")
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
    total = fsum(goals.values())
    if total <= 0.0 or any(weight < 0.0 for weight in goals.values()):
        raise ValueError("goals need weights of no less than nought and a positive total")
    outcomes = reachable(start, actions, alone, steps)
    best = reach = understood = free = fixed = 0.0
    for goal, weight in goals.items():
        def worth(state: S, goal: G = goal) -> float:
            return value(goal, state)

        share = weight / total
        believed = Plans(actions, held, worth)
        best += share * max(worth(state) for state in outcomes)
        reach += share * Plans(actions, alone, worth).worth(start, steps)
        understood += share * judged(start, believed.action, alone, worth, steps)
        free += share * judged(start, believed.action, among, worth, steps)
        fixed += share * judged(start, lambda state, left: default, among, worth, steps)
    return Choice(log(len(outcomes)), best, reach, understood, free, fixed)


def shortfall(levels: Mapping[E, float], floors: Mapping[E, float], slack: float = 1e-9) -> float:
    """How far, in all, the levels fall below the floors, not counting falls within ``slack``."""
    return fsum(floor - levels[entity] for entity, floor in floors.items() if floor - levels[entity] > slack)


def floored(options: Mapping[A, Mapping[E, float]], floors: Mapping[E, float], slack: float = 1e-9) -> A:
    """Of the actions that keep every entity at or above its floor, the one of greatest total; where none does,
    the one of least shortfall, then of greatest total (90.4). The first of those that tie."""
    if not options:
        raise ValueError("there is nothing to choose from")
    kept = [action for action, levels in options.items() if shortfall(levels, floors, slack) == 0.0]
    if kept:
        return max(kept, key=lambda action: fsum(options[action].values()))
    return min(options, key=lambda action: (shortfall(options[action], floors, slack),
                                            -fsum(options[action].values())))


def priced(levels: Mapping[E, float], floors: Mapping[E, float], price: float, slack: float = 1e-9) -> float:
    """The total less ``price`` for each unit of shortfall (90.5)."""
    return fsum(levels.values()) - price * shortfall(levels, floors, slack)


def least_price(options: Mapping[A, Mapping[E, float]], floors: Mapping[E, float], slack: float = 1e-9) -> float:
    """The price above which ``priced`` chooses as ``floored`` does among ``options`` where one keeps every
    floor (90.5): the spread of the totals over the least shortfall; nought where no action misses a floor."""
    missed = [short for short in (shortfall(levels, floors, slack) for levels in options.values()) if short > 0.0]
    if not missed:
        return 0.0
    totals = [fsum(levels.values()) for levels in options.values()]
    return (max(totals) - min(totals)) / min(missed)
