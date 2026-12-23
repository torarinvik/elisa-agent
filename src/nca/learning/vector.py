"""Finite tuple-vector affine interface learning (§36.19), fitted and applied in Elisa.

The vectors kernel fits a map by least squares of least norm (Elisa Learn's Jacobi decomposition) and applies it to a vector
or to many packed ones at a time.
"""

import math
from array import array
from collections.abc import Sequence
from functools import cached_property
from typing import Any

from nca import native
from nca.abi import Contract, Manifest
from nca.learning.observed import FLOATS, called, kept, tuples
from nca.objects import Primitive, contract_data, contract_from, digest


# What refused fits and predictions mean.
_UNFITTED = dict.fromkeys(("Malformed", "Infinite", "Unfitted"), "vector fitting needs finite examples and a finite map")
_UNMAPPED = dict.fromkeys(("Malformed", "Infinite", "Unprojected"), "vector inputs and predictions must be finite and fit the interface")


class VectorAffineAdapter:
    """An affine map from vectors of ``width`` numbers to vectors of ``responses`` numbers.

    ``weights`` holds ``width + 1`` rows of ``responses`` numbers: one row for each input and a
    last row of offsets. The manifest, whose name digests the weights, is made when first read.
    """

    def __init__(self, contract: Contract, weights: Sequence[Sequence[float]], cost: float) -> None:
        shape = "weights must be a nonempty rectangular matrix"
        if not len(weights):
            raise ValueError(shape)
        kernel, rows = native.required("vectors"), kept(weights, listed=True, Uneven=shape)
        self._set(contract, array("d", kernel.kept_numbers(rows)), len(weights) - 1, kernel.vector_width(rows), cost)

    @classmethod
    def packed(cls, contract: Contract, weights: array, width: int, responses: int,
               cost: float) -> "VectorAffineAdapter":
        """An adapter that keeps ``weights``, finite and packed row by row, without copying them."""
        if weights.typecode != "d" or len(weights) != (width + 1) * responses:
            raise ValueError("weights must hold width + 1 rows of the responses")
        adapter = cls.__new__(cls)
        adapter._set(contract, weights, width, responses, cost)
        return adapter

    def _set(self, contract: Contract, weights: array, width: int, responses: int, cost: float) -> None:
        if len(contract.inputs) != 1 or contract.slots:
            raise ValueError("vector adapters require a unary slot-free contract")
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("adapter cost must be finite and nonnegative")
        self._contract, self._weights, self._cost = contract, weights, cost
        self.width, self.responses = width, responses

    @cached_property
    def manifest(self) -> Manifest:
        data = {"contract": contract_data(self._contract), "weights": self.rows(), "cost": self._cost}
        return Manifest(f"learned-vector-affine/{digest(data)}", "1", self._contract, cost=self._cost,
                        effects=frozenset())

    def rows(self) -> list[tuple[float, ...]]:
        """The weights, one tuple for each input and a last one of offsets."""
        return tuples(self._weights, self.width + 1, self.responses)

    def invoke(self, value: tuple[float, ...]) -> tuple[float, ...]:
        return tuple(called(native.required("vectors").map_vector, value, self._weights, self.width, *FLOATS,
                            Uneven="input vector dimension differs from fitted interface", Unprojected=_UNMAPPED["Unprojected"]))

    def invoke_into(self, inputs: array, outputs: array, count: int) -> None:
        """Map ``count`` vectors packed row by row in ``inputs`` into ``outputs``, natively."""
        called(native.required("vectors").apply_affine, self._weights, count, self.width, inputs, outputs, **_UNMAPPED)


class AffineFitting:
    """Fits affine maps to ``count`` packed examples of ``width`` inputs, again and again."""

    def __init__(self, count: int, width: int, responses: int) -> None:
        if type(count) is not int or count < 1 or min(width, responses) < 0:
            raise ValueError("fitting needs at least one example and dimensions of nought or more")
        self.count, self.width, self.responses = count, width, responses

    def fit(self, contract: Contract, inputs: array, outputs: array, *, cost: float) -> VectorAffineAdapter:
        """Fit the map of least squared error, and of least norm where the examples leave it open."""
        if len(inputs) != self.count * self.width or len(outputs) != self.count * self.responses:
            raise ValueError("the examples do not have the fitting's shape")
        weights = array("d", called(native.required("vectors").fit_affine, inputs, outputs, self.count, self.width, **_UNFITTED))
        return VectorAffineAdapter.packed(contract, weights, self.width, self.responses, cost)


def fit_vector_affine(contract: Contract, keys: Sequence[Any], labels: Sequence[Any], *,
                      cost: float) -> VectorAffineAdapter:
    """Fit arbitrary consistent dimensions, including empty vectors.

    Rank-deficient observations use the minimum-norm least-squares solution; this does
    not identify unobserved directions or establish generalization.
    Reject nonfinite data, parameters and predictions. No type alias is created.
    """
    if not len(keys) or len(keys) != len(labels):
        raise ValueError("vector fitting needs aligned nonempty observations")
    kernel, inputs, outputs = native.required("vectors"), kept(keys), kept(labels)
    weights = array("d", called(kernel.fit_affine_vectors, inputs, outputs, **_UNFITTED))
    return VectorAffineAdapter.packed(contract, weights, kernel.vector_width(inputs), kernel.vector_width(outputs), cost)


def load_vector_affine(contract: dict[str, Any], weights: list[list[float]],
                       cost: float) -> VectorAffineAdapter:
    return VectorAffineAdapter(contract_from(contract), weights, cost)


def vector_affine_object(adapter: VectorAffineAdapter, *, size: int) -> Primitive:
    """Snapshot parameters only; training teachers are not runtime dependencies."""
    return Primitive(adapter.manifest, "nca/vector-affine@1",
                     {"contract": contract_data(adapter.manifest.contract),
                      "weights": list(map(list, adapter.rows())), "cost": adapter.manifest.cost},
                     size=size)
