"""Scalar least-squares interface fitting with explicit numeric limits (§36.18)."""

import hashlib
import math
import struct
from array import array
from collections import OrderedDict, deque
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


# Pop transfers exclusive use even if a kernel releases the GIL or a
# nested fit starts. Only a successful solve returns its workspace.
_MAX_RETAINED_ROWS = 65536
_MAX_INPUT_COLUMNS = 128


class _ScalarWorkspace:
    def __init__(self, count: int) -> None:
        self.inputs = np.empty(count)
        self.spare: np.ndarray | None = self.inputs
        self.targets = np.empty(count)
        self.partials = np.empty(count)
        self.coefficients = array("d", [0.0, 0.0])
        self.capacity = min(_MAX_INPUT_COLUMNS, _MAX_RETAINED_ROWS // count)
        self.columns: OrderedDict[int, tuple[tuple[float, ...], np.ndarray]] = OrderedDict()

    def select(self, keys: Sequence[Any]) -> bool:
        """Borrow a validated feature column or reserve private space for a copy."""
        immutable = type(keys) is tuple
        if immutable:
            identity = id(keys)
            saved = self.columns.get(identity)
            if saved is not None:
                # The strong reference keeps the identity unique without comparing
                # floats to other objects that Python considers equal.
                self.columns.move_to_end(identity)
                self.inputs = saved[1]
                return True
        # Lists need a fresh copy each time. Keep their destination available
        # across tuple hits, but let the next tuple miss claim it.
        if self.spare is not None:
            self.inputs = self.spare
        elif len(self.columns) >= self.capacity:
            _, (_, self.inputs) = self.columns.popitem(last=False)
        else:
            self.inputs = np.empty(len(keys))
        self.spare = None if immutable else self.inputs
        return False


_idle: deque[_ScalarWorkspace] = deque(maxlen=1)


def _buffers(count: int) -> _ScalarWorkspace:
    try:
        workspace = _idle.pop()
    except IndexError:
        pass
    else:
        if len(workspace.inputs) == count:
            return workspace
    return _ScalarWorkspace(count)


def fit_affine(contract: Contract, keys: Sequence[Any], labels: Sequence[Any], *,
               cost: float) -> AffineAdapter:
    """Fit scalar finite-float pairs; reject unrepresentable statistics explicitly.

    Constant inputs produce the mean target. Nonconstant inputs whose centered
    variance underflows are rejected instead of silently treated as constant.
    Real-valued least-squares optimality does not prove floating-point accuracy
    or generalization. Select the resulting route on independent observations.
    """
    count = len(keys)
    if count == 0 or count != len(labels):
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
        buffers = _buffers(count)
        reused = copy_inputs and buffers.select(keys)
        inputs, targets = buffers.inputs, buffers.targets
        partials, coefficients = buffers.partials, buffers.coefficients
        # Only a successful exact-float copy can establish this identity.
        # Always read new feedback, even for a repeated input column.
        if reused and copy_targets:
            valid = module.pack_feedback(labels, targets)
        elif copy_inputs and copy_targets:
            valid = module.pack_scalar_examples(keys, labels, inputs, targets)
        elif copy_inputs:
            valid = reused or module.pack_feedback(keys, inputs)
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
    if buffers is not None and count <= _MAX_RETAINED_ROWS:
        if type(keys) is tuple and not reused:
            buffers.columns[id(keys)] = keys, buffers.inputs
        _idle.append(buffers)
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
