"""Many sequences decoded in one native call agree with decoding each alone."""

from typing import Any

import numpy as np
import pytest

from nca import native
from nca.decoding import decode, decode_many

KERNEL: Any = native.load("decoding")


def _batch(generator: np.random.Generator, width: int) -> tuple[np.ndarray, list[int]]:
    lengths = [int(generator.integers(0, 9)) for _ in range(12)] + [1, 0, 20]
    parts = []
    for length in lengths:
        rows = np.log(generator.dirichlet(np.ones(width), size=length)) if length else np.zeros((0, width))
        if length and generator.random() < 0.3:
            rows[generator.integers(0, length), generator.integers(0, width)] = -np.inf
        if length and generator.random() < 0.2:
            rows *= 400.0  # weights below the smallest normal number force log space
        parts.append(rows)
    return np.concatenate(parts), list(np.cumsum(lengths))


@pytest.mark.skipif(getattr(KERNEL, "decode_many", None) is None, reason="native decoding not built")
@pytest.mark.parametrize("alphabet", [(0, 1, 2), (0, 2), (1, 0, 3), (0,)])
@pytest.mark.parametrize("seed", range(6))
def test_decode_many_matches_decode_for_each_sequence(alphabet: tuple[int, ...], seed: int) -> None:
    rows, ends = _batch(np.random.default_rng(seed), len(alphabet))
    batch = decode_many(rows, ends, alphabet)
    for index, end in enumerate(ends):
        first = ends[index - 1] if index else 0
        alone = decode(rows[first:end], alphabet)
        together = batch.decoded(index)
        assert (alone is None) == (together is None) == (not batch.found[index])
        if alone is not None and together is not None:
            assert together.arities == alone.arities
            assert together.log_z == pytest.approx(alone.log_z, rel=1e-12, abs=1e-12)
            np.testing.assert_allclose(together.marginals, alone.marginals, rtol=1e-12, atol=1e-12)


def test_decode_many_refuses_broken_ends_and_inputs_as_decode_does() -> None:
    rows = np.log(np.full((3, 3), 1 / 3))
    with pytest.raises(ValueError):
        decode_many(rows, [2, 1, 3])
    with pytest.raises(ValueError):
        decode_many(rows, [2])
    nan_rows = rows.copy()
    nan_rows[1, 1] = np.nan
    with pytest.raises(ValueError):
        decode_many(nan_rows, [3])


@pytest.mark.skipif(KERNEL is None, reason="native decoding not built")
def test_native_log_weight_validation_preserves_zero_mass() -> None:
    assert KERNEL is not None
    values = np.full(33, -np.inf)
    assert KERNEL.valid_log_weights(values)
    for position in (0, 15, 16, 32):
        for invalid in (np.nan, np.inf):
            values[position] = invalid
            assert not KERNEL.valid_log_weights(values)
        values[position] = 1e308
        assert KERNEL.valid_log_weights(values)
