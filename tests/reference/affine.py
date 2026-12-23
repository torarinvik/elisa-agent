"""Fitting a line in Python, the reference for `nca.learning.affine`."""

import math
from collections.abc import Sequence

from nca.abi import Contract
from nca.learning.affine import AffineAdapter


def fit_affine(contract: Contract, xs: Sequence[float], ys: Sequence[float], *, cost: float) -> AffineAdapter:
    """The line of least squared error through pairs of finite floats, each sum rounded once."""
    count = len(xs)
    middle, response = math.fsum(x / count for x in xs), math.fsum(y / count for y in ys)
    if all(x == xs[0] for x in xs):
        return AffineAdapter(contract, 0.0, response, cost)
    variance = math.fsum((x - middle) ** 2 for x in xs)
    slope = math.fsum((x - middle) * (y - response) for x, y in zip(xs, ys, strict=True)) / variance
    return AffineAdapter(contract, slope, response - slope * middle, cost)
