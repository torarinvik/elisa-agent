"""Least squares of least norm through Elisa Learn agree with NumPy's lstsq they replaced."""

import math
import random
from array import array
from collections import deque
from itertools import chain

import numpy as np
import pytest

from nca import native
from nca.abi import Contract
from nca.learning import affine
from nca.learning.affine import _reference_fit, fit_affine
from nca.learning.numeric import least_squares, regression_direction_packed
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
    assert episodes is not None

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


def test_row_boundaries_survive_packing_checks() -> None:
    # The flat counts match even when one row consumes the next row's value.
    regular = [(1.0,), (2.0,), (3.0,)]
    ragged = [(1.0,), (2.0, 3.0), ()]
    for design, targets in ((ragged, regular), (regular, ragged), ([(), (1.0,)], regular[:2]), ([()], [])):
        with pytest.raises(ValueError, match="rectangular"):
            least_squares(design, targets)


def test_affine_maps_refuse_shapes_that_do_not_fit() -> None:
    episodes = native.load("episodes")
    assert episodes is not None

    def fit(count: int, width: int, inputs: int, outputs: int, weights: int, design: int, work: int) -> int:
        return episodes.fit_affine(array("d", [1.0] * inputs), array("d", [1.0] * outputs), count, width, 0.0,
                                   array("d", bytes(8 * weights)), array("d", bytes(8 * design)),
                                   array("d", bytes(8 * work)))

    assert fit(2, 1, 2, 2, 2, 4, 8) == 1
    for shape in ((0, 1, 0, 0, 0, 0, 4), (2, -1, 2, 2, 2, 4, 8), (2, 1, 3, 2, 2, 4, 8), (2, 1, 2, 3, 2, 4, 8),
                  (2, 1, 2, 2, 3, 4, 8), (2, 1, 2, 2, 2, 5, 8), (2, 1, 2, 2, 2, 4, 7)):
        with pytest.raises(episodes.EpisodeError) as failure:
            fit(*shape)
        assert failure.value.code == 1
    for weights, count, width, inputs, outputs in ((3, 1, 1, 1, 1), (2, 1, 1, 2, 1), (2, 1, 1, 1, 2), (2, -1, 1, 1, 1)):
        with pytest.raises(episodes.EpisodeError) as failure:
            episodes.apply_affine(array("d", [1.0] * weights), count, width, array("d", [1.0] * inputs),
                                  array("d", bytes(8 * outputs)))
        assert failure.value.code == 1
    # A map of nought inputs gives every vector its offsets.
    offsets = array("d", bytes(8 * 4))
    episodes.apply_affine(array("d", [0.5, -0.5]), 2, 0, array("d"), offsets)
    assert list(offsets) == [0.5, -0.5, 0.5, -0.5]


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
    episodes = native.load("episodes")
    assert episodes is not None
    design = array("d", [1.0, 2.0, 3.0])
    direction = array("d", [0.0])
    for width, cutoff, targets, code in (
        (0, 0.0, [0.0, 1.0, 2.0], 1),
        (2, 0.0, [0.0, 1.0], 1),
        (1, 0.0, [0.0, 1.0], 1),
        (1, float("inf"), [0.0, 1.0, 2.0], 1),
        (1, 0.0, [0.0, float("nan"), 2.0], 2),
        (1, 0.0, [-1.79e308, 1.79e308, 1.79e308], 2),
    ):
        with pytest.raises(episodes.EpisodeError) as failure:
            episodes.centered_regression(design, array("d", targets), width, cutoff, direction)
        assert failure.value.code == code
    assert direction == array("d", [0.0])
    assert episodes.centered_regression(design, array("d", [0.0, 2.0, 4.0]), 1, 0.0, direction) == 1
    assert direction == array("d", [2.0])


def test_scalar_regression_preserves_coefficient_identity() -> None:
    contract = Contract(("input",), "output")
    rng = random.Random(4)
    # Includes cases where multiplication and power round differently.
    for _ in range(1000):
        inputs = tuple(rng.random() for _ in range(24))
        targets = tuple(rng.random() for _ in inputs)
        expected = _reference_fit(contract, inputs, targets, 1)
        for column in (inputs, list(inputs), array("d", inputs)):
            actual = fit_affine(contract, column, targets, cost=1)
            assert actual.manifest == expected.manifest
            assert (actual.slope, actual.offset) == (expected.slope, expected.offset)


@pytest.mark.parametrize("packed_input", [True, False])
def test_mixed_scalar_fit_reads_and_validates_each_column(packed_input: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(affine, "_idle", deque(maxlen=1))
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
    buffers = affine._idle[0]
    assert not buffers.columns
    assert all(buffer is not packed for buffer in (buffers.inputs, buffers.targets, buffers.partials, buffers.coefficients))
    for invalid in (math.nan, math.inf, 1, True):
        values[1] = invalid
        with pytest.raises(ValueError, match="finite floats"):
            fit_affine(contract, keys, labels, cost=1.0)


def test_scalar_input_reuse_requires_validated_tuple_identity() -> None:
    contract = Contract(("input",), "output")
    keys = tuple([1.0, 2.0])
    labels = [2.0, 4.0]
    assert fit_affine(contract, keys, labels, cost=1.0).slope == 2.0
    assert affine._idle[0].columns[id(keys)][0] is keys
    labels[1] = 6.0
    assert fit_affine(contract, keys, labels, cost=1.0).slope == 4.0
    # These integers compare equal to the validated floats.
    with pytest.raises(ValueError, match="finite floats"):
        fit_affine(contract, (1, 2), labels, cost=1.0)
    assert not affine._idle
    mutable = list(keys)
    assert fit_affine(contract, mutable, labels, cost=1.0).slope == 4.0
    mutable.reverse()
    assert fit_affine(contract, mutable, labels, cost=1.0).slope == -4.0
    assert not affine._idle[0].columns
    assert fit_affine(contract, keys, labels, cost=1.0).slope == 4.0
    labels[1] = math.nan
    with pytest.raises(ValueError, match="finite floats"):
        fit_affine(contract, keys, labels, cost=1.0)
    assert not affine._idle


def test_packed_inputs_preserve_immutable_columns_without_caching_mutations(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(affine, "_idle", deque(maxlen=1))
    contract = Contract(("input",), "output")
    keys = (0.0, 1.0, 2.0)
    labels = (1.0, 3.0, 5.0)
    packed = array("d", reversed(keys))
    assert fit_affine(contract, keys, labels, cost=1.0).slope == 2.0
    saved = affine._idle[0].columns[id(keys)]
    for slope in (-2.0, 2.0):
        assert fit_affine(contract, packed, labels, cost=1.0).slope == slope
        assert list(affine._idle[0].columns) == [id(keys)]
        assert affine._idle[0].columns[id(keys)] is saved
        packed.reverse()
        assert fit_affine(contract, keys, labels, cost=1.0).slope == 2.0
    packed[0] = math.nan
    with pytest.raises(ValueError):
        fit_affine(contract, packed, labels, cost=1.0)
    assert not affine._idle


def test_mutable_features_share_one_slot_within_the_column_budget(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(affine, "_idle", deque(maxlen=1))
    monkeypatch.setattr(affine, "_MAX_RETAINED_ROWS", 6)
    contract = Contract(("input",), "output")
    first, second, third = (tuple(float(i + j) for i in range(2)) for j in range(3))
    labels = (1.0, 3.0)
    for keys in (first, second, third):
        fit_affine(contract, keys, labels, cost=1.0)
    workspace = affine._idle[0]
    reused = workspace.columns[id(first)][1]
    mutable = list(first)
    for slope in (2.0, -2.0, 2.0):
        assert fit_affine(contract, mutable, labels, cost=1.0).slope == slope
        assert workspace.inputs is reused
        assert list(workspace.columns) == [id(second), id(third)]
        mutable.reverse()
        for keys in (second, third):
            assert fit_affine(contract, keys, labels, cost=1.0).invoke(keys[0]) == 1.0
            assert workspace.inputs is not reused
    # A tuple miss can reclaim the temporary slot without a second eviction.
    fit_affine(contract, first, labels, cost=1.0)
    assert workspace.inputs is reused
    assert list(workspace.columns) == [id(second), id(third), id(first)]
    mutable[0] = math.nan
    with pytest.raises(ValueError, match="finite floats"):
        fit_affine(contract, mutable, labels, cost=1.0)
    assert not affine._idle


def test_scalar_feature_rotation_evicts_the_least_recent_input(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(affine, "_idle", deque(maxlen=1))
    monkeypatch.setattr(affine, "_MAX_RETAINED_ROWS", 6)
    contract = Contract(("input",), "output")
    first, second, third = (tuple(float(i + j) for i in range(3)) for j in range(3))
    labels = [1.0, 3.0, 5.0]
    for column in (first, second, first):
        assert fit_affine(contract, column, labels, cost=1.0).invoke(column[0]) == 1.0
    workspace = affine._idle[0]
    first_buffer = workspace.columns[id(first)][1]
    second_buffer = workspace.columns[id(second)][1]
    assert first_buffer is not second_buffer
    assert fit_affine(contract, third, labels, cost=1.0).invoke(2.0) == 1.0
    assert list(workspace.columns) == [id(first), id(third)]
    assert workspace.columns[id(third)][1] is second_buffer
    labels.reverse()
    assert fit_affine(contract, first, labels, cost=1.0).slope == -2.0
    assert workspace.inputs is first_buffer
    labels[2] = math.inf
    with pytest.raises(ValueError, match="finite floats"):
        fit_affine(contract, third, labels, cost=1.0)
    assert not affine._idle


def test_every_scalar_fit_across_full_workspace_turnover(monkeypatch: pytest.MonkeyPatch) -> None:
    """Sample boundaries cannot detect a stale fit in the middle of a scan."""
    monkeypatch.setattr(affine, "_idle", deque(maxlen=1))
    contract = Contract(("input",), "output")
    columns = [tuple(float((i + shift) % 79) for i in range(4096)) for shift in range(32)]
    resident: dict[int, np.ndarray] = {}
    for epoch, slope in enumerate((2.0, -1.0, 0.5)):
        for shift, keys in enumerate(columns):
            # Change both coefficients on revisit, independently of key identity.
            offset = float(epoch * len(columns) + shift)
            targets = tuple(slope * key + offset for key in keys)
            model = fit_affine(contract, keys, targets, cost=1.0)
            assert (model.slope, model.offset) == (slope, offset), (epoch, shift)
            workspace = affine._idle[0]
            assert len(workspace.columns) <= 16
            resident[id(workspace.inputs)] = workspace.inputs
            assert len(resident) <= 16
            assert np.array_equal(workspace.inputs, keys)
            assert np.array_equal(workspace.targets, targets)
    assert len(resident) == 16


def test_small_scalar_columns_obey_count_and_shape_limits(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(affine, "_idle", deque(maxlen=1))
    monkeypatch.setattr(affine, "_MAX_INPUT_COLUMNS", 3)
    contract = Contract(("input",), "output")
    columns = [(float(index), float(index + 1)) for index in range(5)]
    for column in columns:
        assert fit_affine(contract, column, (1.0, 2.0), cost=1.0).invoke(column[0]) == 1.0
    assert list(affine._idle[0].columns) == [id(column) for column in columns[-3:]]
    other = (0.0, 1.0, 2.0)
    assert fit_affine(contract, other, (1.0, 2.0, 3.0), cost=1.0).slope == 1.0
    assert list(affine._idle[0].columns) == [id(other)]


def test_nested_scalar_fit_keeps_outer_columns_private(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(affine, "_idle", deque(maxlen=1))
    episodes = native.load("episodes")
    assert episodes is not None
    contract = Contract(("input",), "output")
    solve = episodes.scalar_regression
    calls: list[tuple[object, ...]] = []

    def nested(*buffers: object) -> None:
        calls.append(buffers)
        if len(calls) == 1:
            inner = fit_affine(contract, (1.0, 2.0), (3.0, 8.0), cost=1.0)
            assert inner.invoke(3.0) == 13.0
        solve(*buffers)

    monkeypatch.setattr(episodes, "scalar_regression", nested)
    features = (0.0, 1.0)
    outer = fit_affine(contract, features, (1.0, 3.0), cost=1.0)
    assert outer.invoke(3.0) == 7.0
    again = fit_affine(contract, [1.0, 2.0], [4.0, 5.0], cost=1.0)
    assert again.invoke(3.0) == 6.0
    restored = fit_affine(contract, features, [2.0, 5.0], cost=1.0)
    assert restored.invoke(3.0) == 11.0
    assert len(calls) == 4
    for index, (first, inner_buffer, mutable, reused) in enumerate(zip(*calls, strict=True)):
        assert first is reused and first is not inner_buffer
        assert mutable is not inner_buffer
        # Only the list input needs a separate slot. All scratch space is reused.
        assert (mutable is first) == (index != 0)


def test_scalar_scratch_retention_does_not_limit_training(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(affine, "_MAX_RETAINED_ROWS", 2)
    contract = Contract(("input",), "output")
    fit_affine(contract, (1.0, 2.0), (3.0, 5.0), cost=1.0)
    assert len(affine._idle) == 1
    with pytest.raises(ValueError, match="finite floats"):
        fit_affine(contract, (1.0, 2.0), (3.0, math.nan), cost=1.0)
    assert not affine._idle
    larger = fit_affine(contract, (1.0, 2.0, 3.0), (3.0, 5.0, 7.0), cost=1.0)
    assert larger.invoke(4.0) == 9.0 and not affine._idle


def test_scalar_regression_rejects_invalid_inputs_before_publication() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    coefficients = array("d", [12, 34])
    scratch = array("d", [0, 0])
    invalid: list[tuple[list[float], list[float]]] = [
        ([], []), ([1], []), ([1, 2, 3], [1, 2, 3]), ([math.inf], [1]), ([1], [math.nan]),
        ([1e-300, 2e-300], [1, 2]), ([-1e308, 1e308], [0, 1]), ([0, 1e-150], [0, 1e200]),
    ]
    for inputs, targets in invalid:
        with pytest.raises(episodes.EpisodeError):
            episodes.scalar_regression(array("d", inputs), array("d", targets), scratch, coefficients)
        assert list(coefficients) == [12, 34]


def test_scalar_packing_requires_exact_finite_floats_and_aligned_buffers() -> None:
    episodes = native.load("episodes")
    assert episodes is not None

    class Derived(float):
        pass

    contract = Contract(("input",), "output")
    for bad in (1, True, Derived(1), math.nan, math.inf):
        with pytest.raises(ValueError, match="finite floats"):
            fit_affine(contract, (bad,), (2.0,), cost=1)
        with pytest.raises(ValueError, match="finite floats"):
            fit_affine(contract, (2.0,), (bad,), cost=1)
    for left, right in [(1, 2), (2, 1), (2, 3), (3, 2)]:
        assert not episodes.pack_scalar_examples(
            (1.0, 2.0), (3.0, 4.0), array("d", [0.0]) * left, array("d", [0.0]) * right)


def test_bulk_columns_check_counts_even_with_empty_vectors() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    empty = array("d")
    pair = array("d", [0, 0])
    keys = ((), ())
    labels = [(1.0,), (2.0,)]
    assert episodes.pack_affine_examples(keys, labels, 0, 1, empty, pair)
    assert pair.tolist() == [1.0, 2.0]
    assert not episodes.pack_affine_examples(keys, labels[:1], 0, 1, empty, pair)
    assert not episodes.pack_affine_examples(keys, ((),), 0, 0, empty, array("d"))
    assert not episodes.pack_affine_examples(labels, labels, 1, 1, pair, array("d", [0]))
    assert not episodes.pack_scalar_examples([1.0], [2.0, 3.0], array("d", [0]), pair)
    assert not episodes.pack_regression_examples(labels, [1.0], 1, pair, array("d", [0]))
