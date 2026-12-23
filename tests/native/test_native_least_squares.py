"""Least squares of least norm through Elisa Learn agree with NumPy's lstsq they replaced."""

import math
import random
from array import array
from itertools import chain

import numpy as np
import pytest

from nca import native
from nca.abi import Contract
from nca.learning.affine import fit_affine
from nca.learning.numeric import least_squares, regression_direction_packed
from nca.learning.vector import AffineFitting, VectorAffineAdapter, fit_vector_affine
from reference import affine as reference
from without_kernel import without_kernel

pytestmark = pytest.mark.skipif(native.load("vectors") is None, reason="needs the native vectors kernel")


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


def test_only_rows_of_finite_floats_are_solved() -> None:
    assert least_squares([[1.0], (2.0,)], ((2.0, 0.0), [4.0, 0.0])) == [(2.0, 0.0)]
    assert least_squares([(1.0, 0.0), (0.0, 1.0)], [(), ()]) == [(), ()]
    for bad in (math.nan, math.inf, 1, "1"):
        with pytest.raises(ValueError, match="finite floats"):
            least_squares([(1.0,), (bad,)], [(1.0,), (2.0,)])
        with pytest.raises(ValueError, match="finite floats"):
            least_squares([(1.0,), (2.0,)], [(1.0,), (bad,)])
    with pytest.raises(TypeError):
        least_squares([1.0], [(1.0,)])  # type: ignore[list-item]


def test_row_boundaries_survive_packing_checks() -> None:
    # The flat counts match even when one row consumes the next row's value.
    regular = [(1.0,), (2.0,), (3.0,)]
    ragged = [(1.0,), (2.0, 3.0), ()]
    for design, targets in ((ragged, regular), (regular, ragged), ([(), (1.0,)], regular[:2]), ([()], [])):
        with pytest.raises(ValueError, match="rectangular"):
            least_squares(design, targets)


def test_affine_maps_refuse_shapes_that_do_not_fit() -> None:
    kernel = native.required("vectors")

    def fit(count: int, width: int, inputs: int, outputs: int) -> list[float]:
        return kernel.fit_affine(array("d", [1.0] * inputs), array("d", [1.0] * outputs), count, width)

    assert fit(2, 1, 2, 2) == pytest.approx([.5, .5])
    for shape in ((0, 1, 0, 0), (2, 1, 3, 2), (2, 1, 2, 3)):
        with pytest.raises(kernel.VectorError) as failure:
            fit(*shape)
        assert failure.value.variant == "Malformed"
    for weights, count, width, inputs, outputs in ((3, 1, 1, 1, 1), (2, 1, 1, 2, 1), (2, 1, 1, 1, 2)):
        with pytest.raises(kernel.VectorError) as failure:
            kernel.apply_affine(array("d", [1.0] * weights), count, width, array("d", [1.0] * inputs), array("d", bytes(8 * outputs)))
        assert failure.value.variant == "Malformed"
    # A map of nought inputs gives every vector its offsets.
    offsets = array("d", bytes(8 * 4))
    kernel.apply_affine(array("d", [0.5, -0.5]), 2, 0, array("d"), offsets)
    assert list(offsets) == [0.5, -0.5, 0.5, -0.5]


def test_affine_maps_say_what_they_refuse() -> None:
    contract = Contract(("source",), "target")
    adapter = VectorAffineAdapter(contract, [[2.0, 1e308], [0.5, 1e308]], 1.0)
    assert adapter.invoke((0.0,)) == (.5, 1e308)
    for value, text in (((1.0,), "finite and fit"), ((1.0, 2.0), "dimension differs"), ((math.nan,), "finite floats"), ([1.0], "must be tuples")):
        with pytest.raises(ValueError, match=text):
            adapter.invoke(value)  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="finite and fit"):
        adapter.invoke_into(array("d", [math.nan]), array("d", [0.0, 0.0]), 1)
    with pytest.raises(ValueError, match="finite examples"):
        AffineFitting(1, 1, 1).fit(contract, array("d", [math.inf]), array("d", [0.0]), cost=1.0)
    for weights in ([], [[1.0], [1.0, 2.0]]):
        with pytest.raises(ValueError, match="rectangular"):
            VectorAffineAdapter(contract, weights, 1.0)
    with without_kernel("vectors"):
        with pytest.raises(RuntimeError, match="vectors"):
            adapter.invoke((0.0,))
        with pytest.raises(RuntimeError, match="vectors"):
            fit_affine(contract, (1.0,), (2.0,), cost=1.0)


@pytest.mark.parametrize("design, targets", [
    ([(1e16, 7.0), (1.0, 7.0), (-1e16, 7.0)], [1e16, -1.0, -1e16]),
    ([(1.0, 1.0), (2.0, 2.0), (3.0, 3.0)], [5.0, 7.0, 9.0]),
    ([(4.0, 4.0, 2.0), (5.0, 6.0, 8.0)], [1.0, 2.0]),
])
def test_centered_regression_matches_the_reference(
    design: list[tuple[float, ...]], targets: list[float],
) -> None:
    rows, width = len(design), len(design[0])
    means = [math.fsum(x / rows for x in column) for column in zip(*design)]
    mean_target = math.fsum(x / rows for x in targets)
    centered = [tuple(value - mean for value, mean in zip(row, means)) for row in design]
    expected = tuple(row[0] for row in least_squares(centered, [(x - mean_target,) for x in targets]))
    packed = memoryview(array("d", chain.from_iterable(design)))
    assert regression_direction_packed(packed, array("d", targets), width) == expected


def test_centered_regression_checks_bad_inputs_at_the_native_boundary() -> None:
    kernel, design = native.required("vectors"), array("d", [1.0, 2.0, 3.0])
    for width, targets, variant in ((2, [0.0, 1.0], "Malformed"), (1, [0.0, 1.0], "Malformed"),
                                    (1, [0.0, float("nan"), 2.0], "Infinite"), (1, [-1.79e308, 1.79e308, 1.79e308], "Infinite")):
        with pytest.raises(kernel.VectorError) as failure:
            kernel.fit_slopes(design, array("d", targets), width)
        assert failure.value.variant == variant
    assert kernel.fit_slopes(design, array("d", [0.0, 2.0, 4.0]), 1) == [2.0]


def test_scalar_regression_preserves_coefficient_identity() -> None:
    contract = Contract(("input",), "output")
    rng = random.Random(4)
    # Includes cases where multiplication and power round differently.
    for _ in range(1000):
        inputs = tuple(rng.random() for _ in range(24))
        targets = tuple(rng.random() for _ in inputs)
        expected = reference.fit_affine(contract, inputs, targets, cost=1)
        for column in (inputs, list(inputs), array("d", inputs)):
            actual = fit_affine(contract, column, targets, cost=1)
            assert actual.manifest == expected.manifest
            assert (actual.slope, actual.offset) == (expected.slope, expected.offset)


@pytest.mark.parametrize("packed_input", [True, False])
def test_mixed_scalar_fit_reads_and_validates_each_column(packed_input: bool) -> None:
    contract = Contract(("input",), "output")
    packed = array("d", [1.0, 2.0])
    values = [3.0, 5.0]
    keys, labels = (packed, values) if packed_input else (values, packed)
    first = fit_affine(contract, keys, labels, cost=1.0)
    assert first.slope == (2.0 if packed_input else 0.5)
    values[1] = 7.0
    packed[0] = 0.0
    second = fit_affine(contract, keys, labels, cost=1.0)
    assert second.offset == (3.0 if packed_input else -1.5)
    assert first.slope == (2.0 if packed_input else 0.5)
    for invalid in (math.nan, math.inf, 1, True):
        values[1] = invalid
        with pytest.raises(ValueError, match="finite floats"):
            fit_affine(contract, keys, labels, cost=1.0)


def test_scalar_regression_rejects_invalid_inputs() -> None:
    contract, kernel = Contract(("input",), "output"), native.required("vectors")
    for inputs, targets in (([math.inf], [1.0]), ([1.0], [math.nan]), ([1e-300, 2e-300], [1.0, 2.0]), ([-1e308, 1e308], [0.0, 1.0]),
                            ([0.0, 1e-150], [0.0, 1e200])):
        with pytest.raises(ValueError, match="unrepresentable centered variance"):
            fit_affine(contract, array("d", inputs), array("d", targets), cost=1.0)
    for inputs, targets in (([], []), ([1.0], []), ([1.0, 2.0, 3.0], [1.0, 2.0])):
        with pytest.raises(ValueError, match="aligned nonempty"):
            fit_affine(contract, inputs, targets, cost=1.0)
        with pytest.raises(kernel.VectorError):
            kernel.fit_line(array("d", inputs), array("d", targets), array("d", [0.0, 0.0]))


def test_scalar_numbers_are_exact_finite_floats() -> None:
    class Derived(float):
        pass

    contract = Contract(("input",), "output")
    adapter = fit_affine(contract, (1.0, 2.0), (3.0, 5.0), cost=1.0)
    assert adapter.invoke(4.0) == 9.0
    for bad in (1, True, Derived(1), math.nan, math.inf):
        with pytest.raises(ValueError, match="finite floats"):
            fit_affine(contract, (bad,), (2.0,), cost=1)
        with pytest.raises(ValueError, match="finite floats"):
            fit_affine(contract, (2.0,), (bad,), cost=1)
        with pytest.raises(ValueError, match="finite floats"):
            adapter.invoke(bad)
    with pytest.raises(ValueError, match="finite floats"):
        adapter.invoke(1e308)
