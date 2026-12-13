"""Least squares of least norm through Elisa Learn agree with NumPy's lstsq they replaced."""

from array import array

import numpy as np
import pytest

from nca import native
from nca.abi import Contract
from nca.learning.numeric import least_squares
from nca.learning.vector import fit_vector_affine

pytestmark = pytest.mark.skipif(native.load("episodes") is None, reason="needs the native episodes kernel")


@pytest.mark.parametrize("seed", range(4))
def test_solutions_and_ranks_match_numpy(seed: int) -> None:
    rng = np.random.default_rng(seed)
    kinds = set()
    for trial in range(150):
        rows, columns, outputs = int(rng.integers(1, 10)), int(rng.integers(1, 8)), int(rng.integers(0, 4))
        design = rng.normal(size=(rows, columns)) * 10.0 ** float(rng.integers(-3, 4))
        if trial % 3 == 0 and columns > 1:
            design[:, -1] = design[:, 0]
        if trial % 5 == 0 and rows > 2:
            design[-1] = design[0] + design[1]
        targets = rng.normal(size=(rows, outputs))
        expected, _, rank, _ = np.linalg.lstsq(design, targets, rcond=None)
        found = np.array(least_squares(design.tolist(), targets.tolist())).reshape(columns, outputs)
        kinds.add((rank < min(rows, columns), rows < columns))
        assert np.allclose(found, expected, rtol=1e-10, atol=1e-10 * max(1.0, float(np.abs(expected).max(initial=0.0))))
    assert (True, True) in kinds and (True, False) in kinds and (False, True) in kinds


def test_vector_fit_takes_the_least_norm_map() -> None:
    contract = Contract(("hypothetical-vector",), "hypothetical-vector")
    keys = [(1.0, 1.0), (2.0, 2.0), (3.0, 3.0)]
    adapter = fit_vector_affine(contract, keys, [(2.0 * a + 1.0,) for a, _ in keys], cost=1.0)
    # The two inputs always agree, so the fit shares their weight evenly.
    assert adapter.invoke((4.0, 4.0)) == pytest.approx((9.0,))
    assert adapter.invoke((4.0, 0.0)) == pytest.approx((5.0,))
    assert least_squares([], []) == [] and least_squares([()], [(1.0,)]) == []


def test_the_kernel_refuses_shapes_that_do_not_fit() -> None:
    episodes = native.load("episodes")

    def solve(design: int, columns: int, targets: int, solution: int, work: int, cutoff: float = 0.0) -> int:
        return episodes.least_squares(array("d", [1.0] * design), array("d", [1.0] * targets), columns, cutoff,
                                      array("d", bytes(8 * solution)), array("d", bytes(8 * work)))

    assert solve(4, 2, 2, 2, 8) == 1
    for design, columns, targets, solution, work, cutoff in ((4, 3, 2, 3, 12, 0.0), (4, 2, 3, 2, 8, 0.0),
                                                             (4, 2, 2, 3, 8, 0.0), (4, 2, 2, 2, 7, 0.0),
                                                             (0, 1, 0, 0, 1, 0.0), (4, 2, 2, 2, 8, -1.0)):
        with pytest.raises(episodes.EpisodeError) as failure:
            solve(design, columns, targets, solution, work, cutoff)
        assert failure.value.code == 1
    with pytest.raises(ValueError, match="rectangular"):
        least_squares([(1.0, 2.0), (1.0,)], [(1.0,), (2.0,)])
