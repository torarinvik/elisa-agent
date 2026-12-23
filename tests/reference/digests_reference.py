"""Digests of values by their content, written in Python: what the tests compare the kernel with (THEORY §28.5)."""

from __future__ import annotations

import hashlib
import math
from collections.abc import Mapping
from typing import Any

import numpy as np

from nca.abi import Choice

try:
    import torch
except ImportError:
    torch = None


def _feed(sha: Any, value: Any) -> bool:
    """Feed ``value``'s canonical encoding to ``sha``; ``False`` if it has none."""
    if value is None or isinstance(value, bool):
        sha.update(b"n" if value is None else b"T" if value else b"F")
    elif isinstance(value, int):
        sha.update(b"i" + str(value).encode() + b";")
    elif isinstance(value, float):
        if math.isnan(value):
            return False
        sha.update(b"f" + value.hex().encode() + b";")
    elif isinstance(value, str):
        data = value.encode()
        sha.update(b"s" + str(len(data)).encode() + b":" + data)
    elif isinstance(value, (tuple, list)):
        sha.update(b"l" + str(len(value)).encode() + b":")
        return all(_feed(sha, item) for item in value)
    elif isinstance(value, Mapping):
        if any(not isinstance(key, str) for key in value):
            return False
        sha.update(b"d" + str(len(value)).encode() + b":")
        return all(_feed(sha, key) and _feed(sha, value[key]) for key in sorted(value))
    elif isinstance(value, Choice):
        sha.update(b"c" + str(value.index).encode() + b":")
        return _feed(sha, value.value)
    elif isinstance(value, np.ndarray):
        if value.dtype.hasobject:
            return False
        array = np.ascontiguousarray(value)
        sha.update(b"a" + array.dtype.str.encode() + str(array.shape).encode() + b":")
        sha.update(array.tobytes())
    elif torch is not None and isinstance(value, torch.Tensor):
        if value.is_complex() or value.layout != torch.strided:
            return False
        return _feed(sha, value.detach().cpu().numpy())
    else:
        return False
    return True


def value_digest(value: Any) -> str | None:
    """A content digest of ``value``, or ``None`` if its type has no canonical
    encoding. Equal digests mean equal values for the supported types: None,
    booleans, integers, floats (by their exact bits; NaN is unsupported),
    strings, sequences, string-keyed mappings, choices, NumPy arrays and
    tensors (by dtype, shape and bytes; tuples and lists encode alike)."""
    sha = hashlib.sha256()
    return "sha256:" + sha.hexdigest() if _feed(sha, value) else None
