"""Scalar least-squares interface fitting with explicit numeric limits (§36.18)."""

import hashlib
import math
import struct
from array import array
from collections.abc import Sequence
from functools import lru_cache
from typing import Any

import numpy as np

from nca import native
from nca.abi import Contract, Manifest
from nca.learning.numeric import _observation
from nca.objects import Primitive, canonical, contract_data, contract_from, digest


@lru_cache(maxsize=128)
def _identity_prefix(contract: Contract) -> bytes:
    """Reuse only the canonical contract bytes across fits of the same interface."""
    return b'{"contract":' + canonical(contract_data(contract)) + b',"cost":'


@lru_cache(maxsize=128)
def _manifest(contract: Contract, parameters: bytes) -> Manifest:
    """Share only metadata. Byte keys preserve signed zeros across independent fits."""
    slope, offset, cost = struct.unpack("ddd", parameters)
    suffix = f'{cost!r},"offset":{offset!r},"slope":{slope!r}}}'.encode("ascii")
    identity = "sha256:" + hashlib.sha256(_identity_prefix(contract) + suffix).hexdigest()
    return Manifest(f"learned-affine/{identity}", "1", contract, cost=cost, effects=frozenset())


class AffineAdapter:
    def __init__(self, contract: Contract, slope: float, offset: float, cost: float) -> None:
        if len(contract.inputs) != 1 or contract.slots:
            raise ValueError("affine adapters require a unary slot-free contract")
        self.slope, self.offset = _observation(slope), _observation(offset)
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("adapter cost must be finite and nonnegative")
        if (type(contract) is Contract and type(contract.inputs) is tuple
                and type(contract.inputs[0]) is str and type(contract.output) is str
                and type(contract.slots) is tuple and type(contract.relevant) is tuple
                and not contract.relevant and type(cost) is float):
            self.manifest = _manifest(contract, struct.pack("ddd", slope, offset, cost))
            return
        identity = digest({"contract": contract_data(contract), "slope": slope, "offset": offset, "cost": cost})
        self.manifest = Manifest(f"learned-affine/{identity}", "1", contract,
                                 cost=cost, effects=frozenset())

    def invoke(self, value: float) -> float:
        return _observation(self.slope * _observation(value) + self.offset)


def fit_affine(contract: Contract, keys: Sequence[Any], labels: Sequence[Any], *,
               cost: float) -> AffineAdapter:
    """Fit scalar finite-float pairs; reject unrepresentable statistics explicitly.

    Constant inputs produce the mean target. Nonconstant inputs whose centered
    variance underflows are rejected instead of silently treated as constant.
    Real-valued least-squares optimality does not prove floating-point accuracy
    or generalization. Select the resulting route on independent observations.
    """
    if not keys or len(keys) != len(labels):
        raise ValueError("affine fitting needs aligned nonempty observations")
    module = native.load("episodes")
    if module is None:
        return _reference_fit(contract, keys, labels, cost)
    inputs: array | np.ndarray
    targets: array | np.ndarray
    if type(keys) in (tuple, list) and type(labels) in (tuple, list):
        inputs = np.empty(len(keys), dtype=np.float64)
        targets = np.empty(len(keys), dtype=np.float64)
        if not module.pack_scalar_examples(keys, labels, inputs, targets):
            raise ValueError("numeric observations must be finite floats")
    else:
        inputs = _column(keys)
        targets = _column(labels)
    coefficients = array("d", [0.0, 0.0])
    try:
        module.scalar_regression(inputs, targets, np.empty(len(inputs), dtype=np.float64), coefficients)
    except module.EpisodeError as error:
        raise ValueError("unrepresentable centered variance or covariance, or nonfinite floats") from error
    return AffineAdapter(contract, coefficients[0], coefficients[1], cost)


def _column(values: Sequence[Any]) -> array:
    if type(values) is array and values.typecode == "d":
        return values
    return array("d", map(_observation, values))


def _reference_fit(contract: Contract, keys: Sequence[Any], labels: Sequence[Any], cost: float) -> AffineAdapter:
    """Independent scalar reference for runs without native kernels."""
    xs, ys = tuple(map(_observation, keys)), tuple(map(_observation, labels))
    try:
        n = len(xs)
        xm, ym = math.fsum(x / n for x in xs), math.fsum(y / n for y in ys)
        if all(x == xs[0] for x in xs):
            slope, offset = 0.0, ym
        else:
            xx = math.fsum((x - xm) ** 2 for x in xs)
            xy = math.fsum((x - xm) * (y - ym) for x, y in zip(xs, ys, strict=True))
            if not math.isfinite(xx) or not math.isfinite(xy) or xx == 0:
                raise ValueError("unrepresentable centered variance or covariance")
            slope = xy / xx
            offset = ym - slope * xm
        return AffineAdapter(contract, slope, offset, cost)
    except (OverflowError, ValueError) as error:
        raise ValueError(f"affine fit failed within floating-point range: {error}") from error


def load_affine(contract: dict[str, Any], slope: float, offset: float, cost: float) -> AffineAdapter:
    return AffineAdapter(contract_from(contract), slope, offset, cost)


def affine_object(adapter: AffineAdapter, *, size: int) -> Primitive:
    """Snapshot the generic fitted model; no task implementation or teacher is retained."""
    return Primitive(adapter.manifest, "nca/affine@1",
                     {"contract": contract_data(adapter.manifest.contract),
                      "slope": adapter.slope, "offset": adapter.offset, "cost": adapter.manifest.cost},
                     size=size)
