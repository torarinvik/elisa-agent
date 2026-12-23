"""Polynomial measurement interfaces and packed native fitting."""

import math
from array import array
from dataclasses import replace
from functools import cached_property
from typing import Any

from nca import native
from nca.abi import Module
from nca.effects import invoke_scoped
from nca.learning.numeric import _PRECISION
from nca.learning.observed import FLOATS, MOST, called
from nca.native import load
from nca.objects import Constructor, canonical


class PolynomialEncoder:
    """Resource-bounded nonconstant monomials, with an explicit generated interface."""

    def __init__(self, measurement: Module, dimension: int, degree: int, *,
                 max_terms: int, cost: float) -> None:
        if (type(dimension) is not int or dimension < 0 or type(degree) is not int
                or degree < 1 or type(max_terms) is not int or max_terms < 1):
            raise ValueError("invalid polynomial dimensions, degree or term budget")
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("polynomial cost must be finite and nonnegative")
        self._basis = min(dimension, MOST), min(degree, MOST), min(max_terms, MOST)
        if not native.required("vectors").products_fit(*self._basis):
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
        """The coordinates that each monomial multiplies."""
        factors: list[tuple[int, ...]] = []
        native.required("vectors").product_factors(*self._basis, factors)
        return tuple(factors)

    @cached_property
    def _packed_basis(self) -> tuple[array, array]:
        kernel = native.required("vectors")
        return array("q", kernel.product_offsets(*self._basis)), array("q", kernel.product_indices(*self._basis))

    def invoke(self, *inputs: Any) -> tuple[float, ...]:
        return self.encode(invoke_scoped(self.measurement, *inputs))

    def encode(self, value: tuple[float, ...]) -> tuple[float, ...]:
        """The monomials of what the measurement gave for one case."""
        return tuple(called(native.required("vectors").multiply_vector, value, self.dimension, *self._packed_basis, *FLOATS,
                            Uneven="polynomial input dimension differs from training"))

    def fit_packed(self, observations: array | memoryview, feedback: array | memoryview,
                   max_error: float) -> tuple[tuple[float, ...], bool]:
        """Fit a centered projection from packed observations and test its offset residual."""
        if not self.dimension:
            return (), False
        module = load("episodes")
        if module is None or not hasattr(module, "fit_polynomial_projection"):
            raise RuntimeError("packed polynomial fit requires the compiled episodes kernel")
        offsets, indices = self._packed_basis
        weights = array("d", bytes(8 * (len(offsets) - 1)))
        cutoff = _PRECISION * max(len(feedback), len(weights))
        try:
            within = module.fit_polynomial_projection(observations, self.dimension, feedback,
                offsets, indices, cutoff, max_error, weights)
        except module.EpisodeError as error:
            raise ValueError("polynomial fit requires aligned finite data and a settled, finite solution") from error
        return tuple(weights), within
