"""What `nca.buffers` reads of what callers give, against NumPy, and what it hands out."""

from __future__ import annotations

import math
from array import array
from decimal import Decimal
from fractions import Fraction
from typing import Any

import numpy as np
import pytest

from nca import buffers
from nca.buffers import doubles, given, greatest, singles, truths, wholes

KINDS = ("i1", "u1", "i2", "u2", "i4", "u4", "i8", "f2", "f4", "f8", ">f8", "<i4", ">i2")


@pytest.mark.parametrize("kind", KINDS)
@pytest.mark.parametrize("shape", [(0,), (3,), (2, 3), (0, 3), (3, 0), (2, 3, 4)])
def test_numbers_of_every_size_are_read_as_numpy_reads_them(kind: str, shape: tuple[int, ...]) -> None:
    drawn = (np.random.default_rng(7).normal(size=shape) * 50).astype(kind) if kind[-2] in "fi" else np.ones(shape, kind)
    laid = {"plain": drawn, "turned": drawn.T, "every other": drawn[..., ::2], "backward": drawn[::-1]}
    for numbers in laid.values():
        found = doubles(numbers)
        assert found.format == "d" and found.shape == numbers.shape
        np.testing.assert_array_equal(np.asarray(found), numbers.astype(np.float64))
        assert found.tolist() == numbers.astype(np.float64).tolist()
        if all(numbers.shape):
            np.testing.assert_array_equal(np.asarray(doubles(numbers.tolist())), numbers.astype(np.float64))
        if numbers.dtype.kind in "iu":
            np.testing.assert_array_equal(np.asarray(wholes(numbers)), numbers.astype(np.int64))
        elif numbers.size:
            with pytest.raises(TypeError, match="int64"):
                wholes(numbers)


def test_memory_of_the_wanted_kind_is_shared_and_other_memory_copied() -> None:
    for numbers in (np.arange(6.0).reshape(2, 3), array("d", range(6))):
        assert np.shares_memory(np.asarray(doubles(numbers)), np.asarray(numbers))
    assert not np.shares_memory(np.asarray(doubles(whole := np.arange(6))), whole)
    assert np.shares_memory(np.asarray(wholes(whole)), whole)
    room = buffers.room("d", 2, 3)
    np.asarray(room)[1, 2] = 5.0
    assert room[1, 2] == 5.0 and buffers.row(room, 1).tolist() == [0.0, 0.0, 5.0]
    for kind in "dfqB":
        none = buffers.room(kind, 2, 0, 3)
        assert none.format == kind and none.shape == (2, 0, 3) and none.tolist() == [[], []] and none.tobytes() == b""
        assert np.asarray(none).shape == (2, 0, 3) and buffers.kept(none).readonly and buffers.flat(none).tolist() == []
    assert buffers.kept(room).readonly and buffers.kept(room).tolist() == room.tolist()


def test_tensors_are_read_as_they_show_themselves() -> None:
    torch = pytest.importorskip("torch")
    for tensor in (torch.tensor([[1.5, 2.0]]), torch.tensor([[1.5, 2.0]], requires_grad=True), torch.tensor([[1.5, 2.0]], dtype=torch.bfloat16)):
        assert doubles(tensor).tolist() == doubles([list(tensor[0])]).tolist() == [[1.5, 2.0]]
    assert torch.frombuffer(doubles([1.5, 2.0]), dtype=torch.float64).tolist() == [1.5, 2.0]


@pytest.mark.parametrize("wrong", ["ab", ["a"], [b"a"], [None], None, {1: 2.0}, [1j], np.array([1j]), np.array(["2020"], "M8[Y]")])
def test_what_is_no_real_number_is_refused(wrong: Any) -> None:
    for read in (doubles, wholes, given):
        with pytest.raises(TypeError):
            read(wrong)


def test_rows_are_equally_long_and_equally_deep() -> None:
    for ragged in ([[1], [2, 3]], [1, [2]], [[1], 2], [[], [1]], [np.zeros(2), np.zeros(3)]):
        with pytest.raises(ValueError, match="equally long"):
            doubles(ragged)
    endless: list[Any] = []
    endless.append(endless)
    with pytest.raises(RecursionError):
        doubles(endless)


def test_truth_values_are_no_whole_numbers_and_numbers_no_truth_values() -> None:
    assert truths([True, False]).tolist() == truths(np.array([True, False])).tolist() == [1, 0]
    assert doubles([True, 2]).tolist() == [1.0, 2.0]
    for read, wrong in ((wholes, [True]), (wholes, np.array([True])), (truths, [1]), (truths, np.array([1]))):
        with pytest.raises(TypeError):
            read(wrong)


def test_whole_numbers_beyond_64_bits_are_refused_and_never_rounded() -> None:
    large = 2**63
    assert wholes([large - 1, -large]).tolist() == [large - 1, -large]
    assert given(np.array([2**64 - 1], np.uint64)).tolist() == [2**64 - 1]
    for read in (wholes, given):
        with pytest.raises(OverflowError):
            read([large])
    with pytest.raises(OverflowError):
        wholes(np.array([large], np.uint64))
    assert doubles([large]).tolist() == [float(large)]
    with pytest.raises(OverflowError):
        doubles([10**400])


@pytest.mark.parametrize("number", [Fraction(1, 3), Decimal("0.1"), Decimal("0.7"), 2**53 + 1, 2**60 - 1, 0.5, 3, Fraction(-1, 3)])
def test_a_bound_is_never_rounded_past_what_was_given(number: Any) -> None:
    low, near, high = (doubles([number], toward)[0] for toward in (buffers.BELOW, buffers.NEAREST, buffers.ABOVE))
    assert low <= number <= high and near == float(number) and near in (low, high)
    assert high == low if float(number) == number else high == math.nextafter(low, math.inf)


def test_the_greatest_of_each_row_is_the_first_of_equal_ones() -> None:
    draw = np.random.default_rng(3)
    for _ in range(200):
        rows = draw.integers(-3, 4, size=(4, draw.integers(1, 7))).astype(draw.choice(["f8", "f4", "i8", "i1"]))
        if rows.dtype.kind == "f" and draw.random() < 0.3:
            rows[1, draw.integers(rows.shape[1])] = np.nan
        assert greatest(rows) == greatest(rows.tolist()) == rows.argmax(axis=1).tolist()
    assert greatest([[2**53, 2**53 + 1], [0.5]]) == [1, 0]
    for wrong in ([[]], [["a"]], [1]):
        with pytest.raises(ValueError):
            greatest(wrong)


def test_single_precision_and_checks_of_whole_columns() -> None:
    assert singles([[0.1, 2]]).format == "f" and singles([[0.1, 2]]).tolist() == np.float32([[0.1, 2]]).tolist()
    assert buffers.finite(doubles([[1, 2]])) and not buffers.finite(doubles([1, math.inf])) and not buffers.finite(doubles([math.nan]))
    table = wholes([5, 7])
    picked = buffers.picked(table, wholes([1, 0, 1]))
    assert picked is not None and picked.tolist() == [7, 5, 7]
    assert buffers.picked(table, wholes([2])) is None and buffers.picked(table, wholes([-1])) is None
