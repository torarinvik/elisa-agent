"""Explicit Cartesian-product version spaces over independent predictors."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Iterator, Sequence
from itertools import accumulate, chain
from operator import index as integer_index
from typing import Generic, TypeVar, overload

from nca.held import Held
from nca.learning.version_space import Families

X = TypeVar("X")
Y = TypeVar("Y")


class _JointHypotheses(Sequence[Callable[[X], tuple[Y, ...]]], Generic[X, Y]):
    """A lazy compatibility view, including lazy slices."""

    def __init__(self, families: Families, indices: range) -> None:
        self._families, self._indices = families, indices

    def __len__(self) -> int:
        return len(self._indices)

    @overload
    def __getitem__(self, index: int) -> Callable[[X], tuple[Y, ...]]: ...

    @overload
    def __getitem__(self, index: slice) -> _JointHypotheses[X, Y]: ...

    def __getitem__(self, index: int | slice) -> Callable[[X], tuple[Y, ...]] | _JointHypotheses[X, Y]:
        if isinstance(index, slice):
            return _JointHypotheses(self._families, self._indices[index])
        return self._at(self._indices[integer_index(index)])

    def _at(self, position: int) -> Callable[[X], tuple[Y, ...]]:
        selected = self._families.product(position)
        return lambda inputs: tuple(predict(inputs) for predict in selected)

    def __iter__(self) -> Iterator[Callable[[X], tuple[Y, ...]]]:
        return map(self._at, self._indices)


class ProductVersionSpace(Held, Generic[X, Y], settled=("factors", "hypotheses")):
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
        families = Families(tuple(chain.from_iterable(declared)), array("q", accumulate(map(len, declared))))
        if not all(declared) or families.products > max_candidates:
            raise ValueError("a complete bounded product family is required")
        if not observations or any(type(label) is not tuple or len(label) != len(declared)
                                   for _, label in observations):
            raise ValueError("nonempty observations must match the product output arity")
        fitted, self.fit_evaluations = families.fitted(observations, joint=True)
        self._families = fitted
        self.factors: tuple[tuple[Callable[[X], Y], ...], ...] = tuple(
            [fitted.parts[start:end] for start, end in zip([0, *fitted.ends], fitted.ends, strict=False)])
        self.hypotheses: Sequence[Callable[[X], tuple[Y, ...]]] = _JointHypotheses(fitted, range(fitted.products))
        self.prediction_evaluations = 0

    @property
    def hypothesis_count(self) -> int:
        """Exact retained joint count without materializing joint predictors."""
        return self._families.products

    @property
    def component_count(self) -> int:
        """Number of physically retained component choices."""
        return len(self._families.parts)

    def predict(self, inputs: X) -> tuple[Y, ...]:
        spent = array("q", [0])
        try:
            return tuple(self._families.united(inputs, spent))
        finally:
            self.prediction_evaluations += spent[0]

    def refine(self, observations: Sequence[tuple[X, tuple[Y, ...]]]) -> "ProductVersionSpace[X, Y]":
        """Return a filtered product, leaving the existing model unchanged."""
        return ProductVersionSpace(self.factors, observations, max_candidates=self.hypothesis_count)

    def choose_disagreement(self, inputs: Sequence[X], *, max_inputs: int) -> int | None:
        """Rank supplied inputs by the exact largest joint outcome partition."""
        if type(max_inputs) is not int or max_inputs < 1 or len(inputs) > max_inputs:
            raise ValueError("input enumeration exceeds its positive bound")
        spent = array("q", [0])
        try:
            return self._families.question(inputs, spent)
        finally:
            self.prediction_evaluations += spent[0]
