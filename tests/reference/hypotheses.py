"""Behaviour tables and version spaces as they were in Python, to compare the native ones with."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Sequence
from math import prod, sqrt
from typing import Any, Generic, TypeVar

from nca.learning.behaviour_table import Narrowing
from nca.runtime import UnresolvedRequest

Hypothesis = TypeVar("Hypothesis")
X = TypeVar("X")
Y = TypeVar("Y")


def budget_shares(goals: Sequence[int], budget: int) -> tuple[int, ...]:
    """Divide work among contracts in proportion to the root of their goal counts (§50.10)."""
    if budget < 1 or not goals or any(count < 1 for count in goals):
        raise ValueError("a positive budget and positive goal counts are required")
    total = sum(sqrt(count) for count in goals)
    return tuple(max(1, int(budget * sqrt(count) / total)) for count in goals)


class BehaviourTable(Generic[Hypothesis]):
    """Behaviour classes in enumeration order, keyed by a hashable form of their outputs."""

    def __init__(self, pool: Sequence[Any], key: Callable[[Any], Hashable]) -> None:
        if not pool:
            raise ValueError("a behaviour table needs a nonempty pool")
        self.pool, self.key = tuple(pool), key
        self.hypotheses: list[Hypothesis] = []
        self.vectors: list[tuple[Hashable, ...]] = []
        self._seen: set[tuple[Hashable, ...]] = set()

    def add(self, hypothesis: Hypothesis, outputs: Sequence[Any]) -> bool:
        """Keep a hypothesis if its behaviour is new; the earliest of a class is kept."""
        if len(outputs) != len(self.pool):
            raise ValueError("outputs must cover the pool")
        vector = tuple(self.key(output) for output in outputs)
        if vector in self._seen:
            return False
        self._seen.add(vector)
        self.hypotheses.append(hypothesis)
        self.vectors.append(vector)
        return True

    def narrow(self, cases: Sequence[tuple[Any, Any]], run: Callable[[Hypothesis, Any], Any]) -> Narrowing[Hypothesis]:
        """Read a goal's labelled cases in turn until at most one class agrees.

        This needs no chosen inputs. A failing ``run`` should return a value no label equals.
        """
        remaining = list(self.hypotheses)
        labels = evaluations = 0
        for item, label in cases:
            if len(remaining) <= 1 and labels:
                break
            answer = self.key(label)
            labels += 1
            evaluations += len(remaining)
            remaining = [hypothesis for hypothesis in remaining if self.key(run(hypothesis, item)) == answer]
        return Narrowing(remaining[0] if remaining else None, labels, evaluations)


class VersionSpace(Generic[X, Y]):
    """Keep every supplied predictor consistent with observed final answers.

    Sound generalization requires correct observations and a true predictor in
    the complete supplied family. Predictors must remain unchanged and equality
    must faithfully compare outputs. This is not a statistical certificate.
    Callbacks own their execution bounds; a budget exception aborts fitting,
    rather than silently removing a possibly true hypothesis.
    """

    def __init__(self, hypotheses: Sequence[Callable[[X], Y]], observations: Sequence[tuple[X, Y]],
                 *, max_candidates: int) -> None:
        if type(max_candidates) is not int or max_candidates < 1:
            raise ValueError("candidate limit must be positive")
        if not hypotheses or len(hypotheses) > max_candidates or not observations:
            raise ValueError("a complete bounded family and nonempty observations are required")
        retained = []
        self.fit_evaluations = 0
        for predict in hypotheses:
            for inputs, expected in observations:
                self.fit_evaluations += 1
                try:
                    actual = predict(inputs)
                except UnresolvedRequest:
                    break
                if actual != expected:
                    break
            else:
                retained.append(predict)
        if not retained:
            raise ValueError("no hypothesis is consistent with the observations")
        self.hypotheses = tuple(retained)
        self.prediction_evaluations = 0

    @property
    def hypothesis_count(self) -> int:
        """Number of retained joint predictors, including duplicates."""
        return len(self.hypotheses)

    def predict(self, inputs: X) -> Y:
        self.prediction_evaluations += 1
        answer = self.hypotheses[0](inputs)
        for predict in self.hypotheses[1:]:
            self.prediction_evaluations += 1
            if predict(inputs) != answer:
                raise UnresolvedRequest("consistent hypotheses disagree")
        return answer

    def refine(self, observations: Sequence[tuple[X, Y]]) -> "VersionSpace[X, Y]":
        """Return a new version filtered by additional observations.

        The existing version remains unchanged if fitting fails.
        """
        return VersionSpace(self.hypotheses, observations, max_candidates=len(self.hypotheses))

    def choose_disagreement(self, inputs: Sequence[X], *, max_inputs: int) -> int | None:
        """Return the index of the input with the smallest worst-case survivor set.

        No observations are requested. Ties retain input order; predictors
        must all produce an answer or the underlying refusal propagates.
        """
        if type(max_inputs) is not int or max_inputs < 1 or len(inputs) > max_inputs:
            raise ValueError("input enumeration exceeds its positive bound")
        best = None
        best_largest = len(self.hypotheses)
        for position, item in enumerate(inputs):
            groups: list[tuple[Y, int]] = []
            for predict in self.hypotheses:
                self.prediction_evaluations += 1
                answer = predict(item)
                for index, (value, count) in enumerate(groups):
                    if value == answer:
                        groups[index] = (value, count + 1)
                        break
                else:
                    groups.append((answer, 1))
            largest = max(count for _, count in groups)
            if largest < best_largest:
                best, best_largest = position, largest
        return best


class ProductVersionSpace(Generic[X, Y]):
    """Factor a declared full product of pure, total component predictors.

    Outputs are host tuples, with no NCA value type implied. Equality must be
    faithful and component tuples must preserve distinctions. Predictors and
    their execution semantics must remain fixed. The logical joint-family cap
    is checked before fitting; counters count component predictor evaluations.
    This proposal mechanism does not certify its representation or predictions.
    """

    def __init__(self, factors: Sequence[Sequence[Callable[[X], Y]]],
                 observations: Sequence[tuple[X, tuple[Y, ...]]], *, max_candidates: int) -> None:
        if type(max_candidates) is not int or max_candidates < 1:
            raise ValueError("candidate limit must be positive")
        declared = tuple(tuple(factor) for factor in factors)
        if any(not factor for factor in declared) or prod(map(len, declared)) > max_candidates:
            raise ValueError("a complete bounded product family is required")
        if not observations or any(type(label) is not tuple or len(label) != len(declared)
                                   for _, label in observations):
            raise ValueError("nonempty observations must match the product output arity")
        retained = []
        self.fit_evaluations = 0
        for index, factor in enumerate(declared):
            choices = []
            for predict in factor:
                for inputs, expected in observations:
                    self.fit_evaluations += 1
                    try:
                        actual = predict(inputs)
                    except UnresolvedRequest:
                        break
                    if actual != expected[index]:
                        break
                else:
                    choices.append(predict)
            if not choices:
                raise ValueError("no hypothesis is consistent with the observations")
            retained.append(tuple(choices))
        self.factors = tuple(retained)
        self.prediction_evaluations = 0

    @property
    def hypothesis_count(self) -> int:
        """Exact retained joint count without materializing joint predictors."""
        return prod(map(len, self.factors))

    @property
    def component_count(self) -> int:
        """Number of physically retained component choices."""
        return sum(map(len, self.factors))

    def predict(self, inputs: X) -> tuple[Y, ...]:
        result = []
        for factor in self.factors:
            self.prediction_evaluations += 1
            answer = factor[0](inputs)
            for predict in factor[1:]:
                self.prediction_evaluations += 1
                if predict(inputs) != answer:
                    raise UnresolvedRequest("consistent hypotheses disagree")
            result.append(answer)
        return tuple(result)

    def refine(self, observations: Sequence[tuple[X, tuple[Y, ...]]]) -> "ProductVersionSpace[X, Y]":
        """Return a filtered product, leaving the existing model unchanged."""
        return ProductVersionSpace(self.factors, observations, max_candidates=self.hypothesis_count)

    def choose_disagreement(self, inputs: Sequence[X], *, max_inputs: int) -> int | None:
        """Rank supplied inputs by the exact largest joint outcome partition."""
        if type(max_inputs) is not int or max_inputs < 1 or len(inputs) > max_inputs:
            raise ValueError("input enumeration exceeds its positive bound")
        best = None
        best_largest = self.hypothesis_count
        for position, item in enumerate(inputs):
            maxima = []
            for factor in self.factors:
                groups: list[tuple[Y, int]] = []
                for predict in factor:
                    self.prediction_evaluations += 1
                    answer = predict(item)
                    for index, (value, count) in enumerate(groups):
                        if value == answer:
                            groups[index] = (value, count + 1)
                            break
                    else:
                        groups.append((answer, 1))
                maxima.append(max(count for _, count in groups))
            largest = prod(maxima)
            if largest < best_largest:
                best, best_largest = position, largest
        return best
