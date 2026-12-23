"""Scalar least-squares interface fitting with explicit numeric limits (§36.18)."""

import math
from array import array
from collections.abc import Sequence
from functools import cached_property
from typing import Any

from nca import native
from nca.abi import Contract, Manifest
from nca.learning.numeric import _observation
from nca.learning.observed import called, numbers
from nca.objects import Primitive, contract_data, contract_from, digest


class AffineAdapter:
    """A line. The manifest, whose name digests the line, is made when first read."""

    def __init__(self, contract: Contract, slope: float, offset: float, cost: float) -> None:
        if len(contract.inputs) != 1 or contract.slots:
            raise ValueError("affine adapters require a unary slot-free contract")
        self.slope, self.offset = _observation(slope), _observation(offset)
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("adapter cost must be finite and nonnegative")
        self._contract, self._cost = contract, cost

    @cached_property
    def manifest(self) -> Manifest:
        data = {"contract": contract_data(self._contract), "slope": self.slope, "offset": self.offset, "cost": self._cost}
        return Manifest(f"learned-affine/{digest(data)}", "1", self._contract, cost=self._cost, effects=frozenset())

    def invoke(self, value: float) -> float:
        return float(called(native.required("vectors").on_line, value, self.slope, self.offset, float))


def fit_affine(contract: Contract, keys: Sequence[Any], labels: Sequence[Any], *,
               cost: float) -> AffineAdapter:
    """Fit scalar finite-float pairs; reject unrepresentable statistics explicitly.

    Constant inputs produce the mean target. Nonconstant inputs whose centered
    variance underflows are rejected instead of silently treated as constant.
    Real-valued least-squares optimality does not prove floating-point accuracy
    or generalization. Select the resulting route on independent observations.
    Packed ``array`` columns of FP64 numbers are read where they are.
    """
    if not len(keys) or len(keys) != len(labels):
        raise ValueError("affine fitting needs aligned nonempty observations")
    line = array("d", (0.0, 0.0))
    called(native.required("vectors").fit_line, _column(keys), _column(labels), line,
           Infinite="unrepresentable centered variance or covariance, or nonfinite floats")
    return AffineAdapter(contract, *line, cost)


def _column(values: Sequence[Any]) -> array[float]:
    return values if type(values) is array and values.typecode == "d" else numbers(values)


def load_affine(contract: dict[str, Any], slope: float, offset: float, cost: float) -> AffineAdapter:
    return AffineAdapter(contract_from(contract), slope, offset, cost)


def affine_object(adapter: AffineAdapter, *, size: int) -> Primitive:
    """Snapshot the generic fitted model; no task implementation or teacher is retained."""
    return Primitive(adapter.manifest, "nca/affine@1",
                     {"contract": contract_data(adapter.manifest.contract),
                      "slope": adapter.slope, "offset": adapter.offset, "cost": adapter.manifest.cost},
                     size=size)
