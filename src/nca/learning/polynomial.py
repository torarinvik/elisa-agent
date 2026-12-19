"""Polynomial measurement interfaces and packed native fitting."""

import math
from array import array
from dataclasses import replace
from functools import cached_property
from itertools import combinations_with_replacement
from typing import Any

from nca.abi import Module
from nca.effects import invoke_scoped
from nca.learning.numeric import _PRECISION
from nca.learning.vector import _vector
from nca.native import load
from nca.objects import Constructor, canonical


_NATIVE = load("polynomial")


def _polynomial_reference(value: tuple[float, ...],
                          terms: tuple[tuple[int, ...], ...]) -> tuple[float, ...]:
    return tuple(math.prod(value[i] for i in term) for term in terms)


class PolynomialEncoder:
    """Resource-bounded nonconstant monomials, with an explicit generated interface."""

    def __init__(self, measurement: Module, dimension: int, degree: int, *,
                 max_terms: int, cost: float) -> None:
        if (type(dimension) is not int or dimension < 0 or type(degree) is not int
                or degree < 1 or type(max_terms) is not int or max_terms < 1):
            raise ValueError("invalid polynomial dimensions, degree or term budget")
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("polynomial cost must be finite and nonnegative")
        if math.comb(dimension + degree, degree) - 1 > max_terms:
            raise ValueError("polynomial term budget exceeded")
        self.measurement, self.dimension, self.degree = measurement, dimension, degree
        self.constructor = Constructor("polynomial-lift", "1", 0,
            canonical({"source": measurement.manifest.contract.output,
                       "dimension": dimension, "degree": degree,
                       "meaning": "nonconstant monomials by degree then coordinate index"}).decode())
        output = self.constructor.type()
        self.manifest = replace(measurement.manifest,
            module_id=f"{measurement.manifest.module_id}/polynomial/{output}",
            contract=replace(measurement.manifest.contract, output=output),
            cost=measurement.manifest.cost + cost)

    @cached_property
    def terms(self) -> tuple[tuple[int, ...], ...]:
        powers = range(1, self.degree + 1) if self.dimension else ()
        return tuple(term for power in powers
                     for term in combinations_with_replacement(range(self.dimension), power))

    @cached_property
    def _packed_basis(self) -> tuple[array, array]:
        offsets, indices = array("q", [0]), array("q")
        for term in self.terms:
            indices.extend(term)
            offsets.append(len(indices))
        return offsets, indices

    def invoke(self, *inputs: Any) -> tuple[float, ...]:
        return self.encode(invoke_scoped(self.measurement, *inputs))

    def encode(self, value: tuple[float, ...]) -> tuple[float, ...]:
        """Evaluate a training snapshot using the same validated polynomial path."""
        value = _vector(value)
        if len(value) != self.dimension:
            raise ValueError("polynomial input dimension differs from training")
        if _NATIVE is None:
            result = _polynomial_reference(value, self.terms)
        else:
            offsets, indices = self._packed_basis
            result = tuple(_NATIVE.monomials(array("d", value), offsets, indices))
            if len(result) != len(self.terms):
                raise RuntimeError("native polynomial evaluator returned an invalid term count")
        return _vector(result)


    def fit_packed(self, observations: array | memoryview, feedback: array | memoryview,
                   max_error: float) -> tuple[tuple[float, ...], bool]:
        """Fit a centered projection from packed observations and test its offset residual."""
        if not self.dimension:
            return (), False
        module = load("episodes")
        if module is None or not hasattr(module, "fit_polynomial_projection"):
            raise RuntimeError("packed polynomial fit requires the compiled episodes kernel")
        offsets, indices = self._packed_basis
        weights = array("d", bytes(8 * len(self.terms)))
        cutoff = _PRECISION * max(len(feedback), len(weights))
        try:
            within = module.fit_polynomial_projection(observations, self.dimension, feedback,
                offsets, indices, cutoff, max_error, weights)
        except module.EpisodeError as error:
            raise ValueError("polynomial fit requires aligned finite data and a settled, finite solution") from error
        return tuple(weights), within
