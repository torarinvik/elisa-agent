"""A table of hypothesis behaviours on a shared pool of inputs.

One enumeration can serve every goal with the same contract, needing no labels: a
goal narrows the table on a few of its own cases, and a goal whose label matches no
remaining class lies outside the table. Narrowing only proposes a hypothesis, which
must still pass independent fresh cases before admission.
"""

from array import array
from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass
from typing import Any, Generic, TypeVar

from nca import native
from nca.learning.references import subjects as reference

Hypothesis = TypeVar("Hypothesis")


def budget_shares(goals: Sequence[int], budget: int) -> tuple[int, ...]:
    """Divide work among contracts in proportion to the root of their goal counts (§50.10)."""
    if budget < 1 or not goals or any(count < 1 for count in goals):
        raise ValueError("a positive budget and positive goal counts are required")
    return tuple((native.load("searches") or reference).budget_shares(array("q", goals), budget))


@dataclass(frozen=True)
class Narrowing(Generic[Hypothesis]):
    """The hypothesis a goal's own cases leave, if one, with what finding it cost."""

    hypothesis: Hypothesis | None
    labels: int
    evaluations: int


class BehaviourTable(Generic[Hypothesis]):
    """Behaviour classes in enumeration order, keyed by a hashable form of their outputs."""

    def __init__(self, pool: Sequence[Any], key: Callable[[Any], Hashable]) -> None:
        if not pool:
            raise ValueError("a behaviour table needs a nonempty pool")
        self.pool, self.key = tuple(pool), key
        self.hypotheses: list[Hypothesis] = []
        self._native: Any = native.load("searches") or reference
        self._classes = self._native.behaviour_classes(len(self.pool))
        self._numbers: dict[Hashable, int] = {}

    def add(self, hypothesis: Hypothesis, outputs: Sequence[Any]) -> bool:
        """Keep a hypothesis if its behaviour is new; the earliest of a class is kept."""
        if len(outputs) != len(self.pool):
            raise ValueError("outputs must cover the pool")
        new = self._native.add_behaviour(self._classes, array("q", [self._number(output) for output in outputs]))
        if new:
            self.hypotheses.append(hypothesis)
        return new

    @property
    def vectors(self) -> list[tuple[Hashable, ...]]:
        """The keys of each kept hypothesis's outputs on the pool."""
        keys = list(self._numbers)
        return [tuple([keys[number] for number in self._native.behaviour_of(self._classes, place)])
                for place in range(len(self.hypotheses))]

    def _number(self, output: Any) -> int:
        """The kernel's number for an output: those with equal keys have the same."""
        return self._numbers.setdefault(self.key(output), len(self._numbers))

    def narrow(self, cases: Sequence[tuple[Any, Any]], run: Callable[[Hypothesis, Any], Any]) -> Narrowing[Hypothesis]:
        """Read a goal's labelled cases in turn until at most one class agrees.

        This needs no chosen inputs. A failing ``run`` should return a value no label equals.
        """
        def answer(hypothesis: int, case: int) -> int:
            item, label = cases[case]
            return self._number(label if hypothesis < 0 else run(self.hypotheses[hypothesis], item))
        found, labels, evaluations = self._native.narrow_hypotheses(len(self.hypotheses), len(cases), answer)
        return Narrowing(self.hypotheses[found] if found >= 0 else None, labels, evaluations)
