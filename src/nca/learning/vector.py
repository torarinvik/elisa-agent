"""Finite tuple-vector affine interface learning (§36.19), fitted and applied in Elisa.

The episodes kernel fits a map by least squares of least norm (Elisa Learn's Jacobi
decomposition) and applies it a batch of vectors at a time. ``AffineFitting`` keeps the
buffers for fitting packed examples of one shape again and again. ``fit_vector_affine``
can validate and pack ordinary tuples through the native boundary.
"""

import math
from array import array
from collections.abc import Callable, Sequence
from functools import cached_property
from itertools import chain
from typing import Any

from nca import native
from nca.abi import Contract, Manifest
from nca.learning.numeric import _PRECISION, _observation
from nca.objects import Primitive, contract_data, contract_from, digest


def _vector(value: Any) -> tuple[float, ...]:
    if not isinstance(value, tuple):
        raise ValueError("vector observations must be tuples of finite floats")
    return tuple(_observation(x) for x in value)


def _episodes() -> Any:
    module = native.load("episodes")
    if module is None or not hasattr(module, "fit_affine"):
        raise RuntimeError("affine maps require a compiled episodes extension with fit_affine")
    return module


class VectorAffineAdapter:
    """An affine map from vectors of ``width`` numbers to vectors of ``responses`` numbers.

    ``weights`` holds ``width + 1`` rows of ``responses`` numbers: one row for each input and a
    last row of offsets. The manifest, whose name digests the weights, is made when first read.
    """

    def __init__(self, contract: Contract, weights: Sequence[Sequence[float]], cost: float) -> None:
        rows = [tuple(_observation(x) for x in row) for row in weights]
        if not rows or any(len(row) != len(rows[0]) for row in rows):
            raise ValueError("weights must be a nonempty rectangular matrix")
        self._set(contract, array("d", chain.from_iterable(rows)), len(rows) - 1, len(rows[0]), cost)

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
    def _apply(self) -> Callable[..., None]:
        return _episodes().apply_affine

    @cached_property
    def manifest(self) -> Manifest:
        data = {"contract": contract_data(self._contract), "weights": self.rows(), "cost": self._cost}
        return Manifest(f"learned-vector-affine/{digest(data)}", "1", self._contract, cost=self._cost,
                        effects=frozenset())

    def rows(self) -> list[tuple[float, ...]]:
        """The weights, one tuple for each input and a last one of offsets."""
        responses = self.responses
        return [tuple(self._weights[row * responses:(row + 1) * responses]) for row in range(self.width + 1)]

    def invoke(self, value: tuple[float, ...]) -> tuple[float, ...]:
        vector = _vector(value)
        if len(vector) != self.width:
            raise ValueError("input vector dimension differs from fitted interface")
        outputs = array("d", bytes(8 * self.responses))
        self.invoke_into(array("d", vector), outputs, 1)
        return tuple(outputs)

    def invoke_into(self, inputs: array, outputs: array, count: int) -> None:
        """Map ``count`` vectors packed row by row in ``inputs`` into ``outputs``, natively."""
        try:
            self._apply(self._weights, count, self.width, inputs, outputs)
        except _episodes().EpisodeError as error:
            raise ValueError("vector inputs and predictions must be finite and fit the interface") from error


class AffineFitting:
    """Buffers for fitting affine maps to ``count`` packed examples of ``width`` inputs, reused."""

    def __init__(self, count: int, width: int, responses: int) -> None:
        if type(count) is not int or count < 1 or min(width, responses) < 0:
            raise ValueError("fitting needs at least one example and dimensions of nought or more")
        self.count, self.width, self.responses = count, width, responses
        self._design = array("d", bytes(8 * count * (width + 1)))
        self._work = array("d", bytes(8 * (count * (width + 1) + (width + 1) ** 2)))
        self._cutoff = _PRECISION * max(count, width + 1)
        self._fit = _episodes().fit_affine

    def fit(self, contract: Contract, inputs: array, outputs: array, *, cost: float) -> VectorAffineAdapter:
        """Fit the map of least squared error, and of least norm where the examples leave it open."""
        if len(inputs) != self.count * self.width or len(outputs) != self.count * self.responses:
            raise ValueError("the examples do not have the fitting's shape")
        weights = array("d", bytes(8 * (self.width + 1) * self.responses))
        try:
            self._fit(inputs, outputs, self.count, self.width, self._cutoff, weights, self._design, self._work)
        except _episodes().EpisodeError as error:
            raise ValueError("vector fitting needs finite examples and a finite map") from error
        return VectorAffineAdapter.packed(contract, weights, self.width, self.responses, cost)


def fit_vector_affine(contract: Contract, keys: Sequence[Any], labels: Sequence[Any], *,
                      cost: float) -> VectorAffineAdapter:
    """Fit arbitrary consistent dimensions, including empty vectors.

    Rank-deficient observations use the minimum-norm least-squares solution; this does
    not identify unobserved directions or establish generalization.
    Reject nonfinite data, parameters and predictions. No type alias is created.
    """
    if not keys or len(keys) != len(labels):
        raise ValueError("vector fitting needs aligned nonempty observations")
    if (type(keys) in (list, tuple) and type(labels) in (list, tuple)
            and type(keys[0]) is tuple and type(labels[0]) is tuple):
        pack = getattr(native.load("episodes"), "pack_affine_examples", None)
        if pack is not None:
            width, responses = len(keys[0]), len(labels[0])
            inputs = array("d", bytes(8 * len(keys) * width))
            outputs = array("d", bytes(8 * len(labels) * responses))
            if pack(tuple(keys), tuple(labels), width, responses, inputs, outputs):
                return AffineFitting(len(keys), width, responses).fit(contract, inputs, outputs, cost=cost)
    xs, ys = list(map(_vector, keys)), list(map(_vector, labels))
    if any(len(x) != len(xs[0]) for x in xs) or any(len(y) != len(ys[0]) for y in ys):
        raise ValueError("inconsistent vector dimensions")
    fitting = AffineFitting(len(xs), len(xs[0]), len(ys[0]))
    return fitting.fit(contract, array("d", chain.from_iterable(xs)), array("d", chain.from_iterable(ys)),
                       cost=cost)


def load_vector_affine(contract: dict[str, Any], weights: list[list[float]],
                       cost: float) -> VectorAffineAdapter:
    return VectorAffineAdapter(contract_from(contract), weights, cost)


def vector_affine_object(adapter: VectorAffineAdapter, *, size: int) -> Primitive:
    """Snapshot parameters only; training teachers are not runtime dependencies."""
    return Primitive(adapter.manifest, "nca/vector-affine@1",
                     {"contract": contract_data(adapter.manifest.contract),
                      "weights": [list(row) for row in adapter.rows()], "cost": adapter.manifest.cost},
                     size=size)
