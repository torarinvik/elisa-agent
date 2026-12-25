"""Numbers that callers give and get.

They come in whatever lends its memory (the buffer protocol: ``array``, ``memoryview``, the arrays of NumPy), in what shows itself
as such an array through ``__array__`` (the tensors of PyTorch), or in sequences of numbers and of rows. They go out as
memoryviews, which index as ``numbers[row, column]``, become lists by ``tolist()``, and are read without a copy by
``numpy.asarray(numbers)`` and ``torch.frombuffer(numbers, dtype=...)``. The kernel ``buffers`` reads what is given.
"""

from __future__ import annotations

from array import array
from functools import cache
import math
from typing import Any

from nca import native

_KINDS = (float, int, bool, str, bytes)
_REAL, _WHOLE, _GIVEN, _TRUTH = 0, 1, 2, 3
_LETTERS = "dqB"
_NEEDED = {_WHOLE: "whole numbers (int64)", _TRUTH: "truth values"}
BELOW, NEAREST, ABOVE = -1, 0, 1
"""Where a number goes that binary64 doesn't hold."""


@cache
def _kernel() -> Any:
    return native.required("buffers")


def _read(values: Any, wanted: int, toward: int = NEAREST) -> memoryview:
    kernel, found = _kernel(), []
    try:
        kernel.read_numbers(values, wanted, toward, _KINDS, found)
    except kernel.GivenNumbersError as error:
        if error.variant == "Ragged":
            raise ValueError("rows of numbers must be equally long") from None
        raise TypeError(f"{_NEEDED.get(wanted, 'real numbers')} are needed") from None
    if len(found) == 1:
        view: memoryview = found[0]
        return view
    memory, letter, *shape = found
    return _shaped(memoryview(memory), _LETTERS[letter], shape)


def _kind(numbers: memoryview) -> str:
    """The letter of the numbers, one for each size: C has two types of 64 bits on most machines."""
    letter = numbers.format.lstrip("<=@")
    return {"l": "q", "L": "Q"}.get(letter, letter) if numbers.itemsize == 8 else letter


def _shaped(memory: memoryview, kind: str, shape: Any) -> memoryview:
    if len(shape) == 1 and not shape[0]:
        return memoryview(array(kind))
    if 0 not in shape:
        return memory.cast("B").cast(kind, tuple(shape))
    found: list[memoryview] = []  # no cast gives rows where there are no numbers
    _kernel().empty_rows(array(kind), array("q", shape), found)
    return found[0]


def doubles(values: Any, toward: int = NEAREST) -> memoryview:
    """Numbers in binary64, in rows as they are given: the memory itself where it holds just these."""
    if type(values) is memoryview and values.format == "d" and values.c_contiguous:
        return values
    return _read(values, _REAL, toward)


def wholes(values: Any) -> memoryview:
    """Whole numbers of 64 bits. Others, truth values among them, are refused with a ``TypeError``, and larger ones with an ``OverflowError``."""
    return _read(values, _WHOLE)


def singles(values: Any) -> memoryview:
    """Numbers in binary32, in rows as they are given."""
    numbers = given(values)
    return numbers if numbers.format == "f" else _shaped(memoryview(array("f", flat(numbers))), "f", numbers.shape)


def given(values: Any) -> memoryview:
    """Numbers of binary32, binary64 or 64 bits as they are given, and the nearest of these for all others."""
    return _read(values, _GIVEN)


def truths(values: Any) -> memoryview:
    """Truth values as bytes, 1 or 0 each. Numbers are refused with a ``TypeError``."""
    found = _read(values, _TRUTH)
    return _shaped(found, "B", found.shape)


def greatest(rows: Any) -> list[int]:
    """Where the greatest number of each row stands, the first of equal ones, and the first that is NaN if one is."""
    kernel = _kernel()
    try:
        return list(kernel.greatest_places(rows, _KINDS))
    except kernel.GivenNumbersError as error:
        raise ValueError("each row needs real numbers, and at least one") from error


def flat(numbers: memoryview) -> memoryview:
    """The numbers of all rows one after another, in the same memory."""
    if numbers.ndim == 1:
        return numbers
    kind = _kind(numbers)
    return numbers.cast("B").cast(kind) if numbers.nbytes else memoryview(array(kind))


def room(kind: str, *shape: int) -> memoryview:
    """Zeros for a kernel to write over: ``d`` binary64, ``f`` binary32, ``q`` whole numbers, ``B`` bytes."""
    return _shaped(memoryview(array(kind, bytes(math.prod(shape) * array(kind).itemsize))), kind, shape)


def finite(numbers: memoryview) -> bool:
    """Whether each of some numbers of binary64 is finite."""
    return bool(_kernel().finite_numbers(flat(numbers)))


def picked(table: memoryview, places: memoryview) -> memoryview | None:
    """The whole numbers at some places of a table, or ``None`` where one of these is none of its places."""
    output = room("q", len(places))
    return output if _kernel().picked_numbers(table, places, output) else None


def rows(numbers: memoryview, first: int, last: int) -> memoryview:
    """The rows from the first to before the last, in the same memory."""
    each = math.prod(numbers.shape[1:])
    return _shaped(flat(numbers)[first * each:last * each], _kind(numbers), (last - first, *numbers.shape[1:]))


def row(numbers: memoryview, place: int) -> memoryview:
    """One row of two dimensions, in the same memory."""
    width = numbers.shape[1]
    return flat(numbers)[place * width:(place + 1) * width]


def in_rows(numbers: memoryview, *shape: int) -> memoryview:
    """The same memory in rows of these lengths."""
    return _shaped(numbers, _kind(numbers), shape)


def copied(numbers: memoryview) -> memoryview:
    """A copy to write over."""
    return _shaped(memoryview(bytearray(numbers)), _kind(numbers), numbers.shape)


def kept(numbers: memoryview) -> memoryview:
    """A copy that nobody can change."""
    return _shaped(memoryview(numbers.tobytes()), _kind(numbers), numbers.shape).toreadonly()
