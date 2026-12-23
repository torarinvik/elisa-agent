"""Looking where it matters (THEORY §89.1).

A belief weighs worlds; each action is worth something in each world. A look shows an outcome with a chance
that depends on the world, and is worth what acting after it adds over acting now, less its price: the value of
information, with the worth of the best action as what follows. A look
is taken only where it pays; one that cannot change the choice is worth nothing (89.2), however uncertain the
belief. The worlds, actions, looks and values are the caller's.
"""

from __future__ import annotations

from array import array
from collections.abc import Collection, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from itertools import chain
from typing import Any, TypeVar

from nca import native

A = TypeVar("A", bound=Hashable)


@dataclass(frozen=True)
class Look:
    """A look: for each world, the chance of each outcome it may show, and what it costs."""

    name: Hashable
    chances: Sequence[Sequence[float]]
    price: float = 0.0


def _flat(rows: Collection[Sequence[float]], width: int) -> array[float]:
    """Rows of one width after one another."""
    if any(len(row) != width for row in rows):
        raise ValueError("expected one number for each world, or for each outcome in each world")
    return array("d", chain.from_iterable(rows))


def _asked(function: str, *arguments: object) -> Any:
    kernel = native.required("acting")
    try:
        return getattr(kernel, function)(*arguments)
    except kernel.LookingError as error:
        raise ValueError({
            "Shape": "expected one observation distribution per prior hypothesis, and an action to take",
            "Chances": "expected probability distributions, nonnegative opportunities and a finite nonnegative price",
            "Impossible": "the outcome was given no chance in any world believed in"}[error.variant]) from error


def _shown(look: Look, worlds: int) -> tuple[array[float], int]:
    """A look's chances world by world, and how many outcomes it has."""
    outcomes = len(look.chances[0]) if len(look.chances) else 0
    if len(look.chances) != worlds:
        raise ValueError("expected one observation distribution per prior hypothesis")
    return _flat(look.chances, outcomes), outcomes


def worth(belief: Sequence[float], values: Mapping[A, Sequence[float]], action: A) -> float:
    """What one action is worth under a belief."""
    return _asked("acting_worth", array("d", belief), _flat([values[action]], len(belief)))


def best(belief: Sequence[float], values: Mapping[A, Sequence[float]]) -> A:
    """The action worth most under a belief, the first of those that tie."""
    return tuple(values)[_asked("best_action", array("d", belief), _flat(values.values(), len(belief)))]


def acting(belief: Sequence[float], values: Mapping[A, Sequence[float]]) -> float:
    """What acting now is worth: the worth of the best action."""
    return _asked("acting_worth", array("d", belief), _flat(values.values(), len(belief)))


def look_worth(belief: Sequence[float], values: Mapping[A, Sequence[float]], look: Look,
               opportunities: int = 1) -> float:
    """What a look adds to acting, over as many choices as it serves, less its price (89.1)."""
    chances, outcomes = _shown(look, len(belief))
    return _asked("look_gain", array("d", belief), _flat(values.values(), len(belief)), chances, outcomes, look.price,
                  opportunities)


def where_to_look(belief: Sequence[float], values: Mapping[A, Sequence[float]], looks: Iterable[Look],
                  opportunities: int = 1) -> Look | None:
    """The look that adds most to acting for its price, or nothing where none adds more than it costs."""
    offered = tuple(looks)
    shown = [_shown(look, len(belief)) for look in offered]
    chosen = _asked("best_look", array("d", belief), _flat(values.values(), len(belief)),
                    array("d", chain.from_iterable(chances for chances, _ in shown)),
                    array("q", (outcomes for _, outcomes in shown)), array("d", (look.price for look in offered)),
                    opportunities)
    return offered[chosen] if chosen >= 0 else None


def after(belief: Sequence[float], look: Look, outcome: int) -> tuple[float, ...]:
    """The belief once a look has shown an outcome."""
    left = array("d", bytes(8 * len(belief)))
    _asked("after_look", array("d", belief), array("d", (chances[outcome] for chances in look.chances)), left)
    return tuple(left)
