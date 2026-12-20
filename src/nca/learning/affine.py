"""Scalar least-squares interface fitting with explicit numeric limits (§36.18)."""

import hashlib
import math
import struct
from array import array
from collections import deque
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


# Pop transfers exclusive use even when native execution releases the GIL
# or a nested fit starts. One idle set holds at most 1.5 MiB of numeric
# storage and one validated tuple of at most 65,536 exact float inputs.
_ScalarBuffers = tuple[np.ndarray, np.ndarray, np.ndarray, array]
_IdleFit = tuple[_ScalarBuffers, tuple[float, ...] | None]
_idle: deque[_IdleFit] = deque(maxlen=1)
_MAX_RETAINED_ROWS = 65536


def _buffers(count: int) -> _IdleFit:
    try:
        buffers, previous = _idle.pop()
    except IndexError:
        pass
    else:
        if len(buffers[0]) == count:
            return buffers, previous
    return (np.empty(count), np.empty(count), np.empty(count), array("d", [0.0, 0.0])), None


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
    buffers = None
    inputs: array | np.ndarray
    targets: array | np.ndarray
    copy_inputs = type(keys) in (tuple, list)
    copy_targets = type(labels) in (tuple, list)
    if copy_inputs or copy_targets:
        buffers, previous = _buffers(len(keys))
        inputs, targets, partials, coefficients = buffers
        # Only a successful exact-float copy can establish this identity.
        # Always read new feedback, even for a repeated input column.
        if keys is previous and copy_targets:
            valid = module.pack_feedback(labels, targets)
        elif copy_inputs and copy_targets:
            valid = module.pack_scalar_examples(keys, labels, inputs, targets)
        elif copy_inputs:
            valid = keys is previous or module.pack_feedback(keys, inputs)
            targets = _column(labels)
        else:
            inputs = _column(keys)
            valid = module.pack_feedback(labels, targets)
        if not valid:
            raise ValueError("numeric observations must be finite floats")
    else:
        inputs = _column(keys)
        targets = _column(labels)
        partials = np.empty(len(inputs), dtype=np.float64)
        coefficients = array("d", [0.0, 0.0])
    try:
        module.scalar_regression(inputs, targets, partials, coefficients)
    except module.EpisodeError as error:
        raise ValueError("unrepresentable centered variance or covariance, or nonfinite floats") from error
    slope, offset = coefficients
    if buffers is not None and len(inputs) <= _MAX_RETAINED_ROWS:
        _idle.append((buffers, keys if type(keys) is tuple else None))
    return AffineAdapter(contract, slope, offset, cost)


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
