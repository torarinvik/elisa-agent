"""Cases that an expert measures as vectors of finite numbers, for the native kernel that learns representations from them."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Sequence
from functools import partial
from typing import TYPE_CHECKING, Any, TypeVar

from nca import native
from nca.abi import Module
from nca.effects import check_snapshot, invoke_scoped, invoke_snapshot

if TYPE_CHECKING:
    from nca.native.vectors import MeasuredVectors

_Answer = TypeVar("_Answer")
MOST = (1 << 63) - 1
# Python's type of numbers, and what refuses a vector that is no tuple.
FLOATS = (float, (ValueError, "vector observations must be tuples of finite floats"))
# What the kernel's refusals mean.
REFUSALS = {"Infinite": "numeric observations must be finite floats", "Uneven": "inconsistent vector dimensions",
            "Distant": "prototype distances or means exceed finite range", "Unprojected": "projection exceeds finite range",
            "Misplaced": "placed boundary must stay inside the observed gap (lower, upper]",
            "Unfitted": "least-squares solver did not settle"}


def called(function: Callable[..., _Answer], *arguments: Any, **meanings: str) -> _Answer:
    """What a function of the kernel answers. ``meanings`` says what its refusals mean where that is not as in ``REFUSALS``."""
    try:
        return function(*arguments)
    except native.required("vectors").VectorError as error:
        raise ValueError((REFUSALS | meanings).get(error.variant, str(error))) from None


def vector(value: Any) -> tuple[float, ...]:
    """The numbers of a tuple of finite floats."""
    return tuple(called(native.required("vectors").read_vector, value, *FLOATS))


def numbers(values: Sequence[float]) -> array[float]:
    """Finite floats packed."""
    packed = array("d", bytes(8 * len(values)))
    called(native.required("vectors").read_numbers, tuple(values), packed)
    return packed


def kept(vectors: Sequence[Any], *, listed: bool = False, **meanings: str) -> MeasuredVectors:
    """Vectors that need no measuring, kept in the kernel like measured ones. With ``listed`` any sequence of floats is one."""
    return called(native.required("vectors").keep_vectors, tuple(vectors), listed, *FLOATS, **meanings)


def tuples(packed: array[float], rows: int, width: int) -> list[tuple[float, ...]]:
    """Packed rows, a tuple of ``width`` numbers for each."""
    given: list[tuple[float, ...]] = []
    called(native.required("vectors").give_rows, packed, rows, width, given)
    return given


class Observed:
    """The cases of a training call and what an expert measures of them.

    With ``reuse`` the first measurement stands for all later ones, which needs an expert without effects and slots. Otherwise
    the kernel asks the expert again, which ``caller`` lets it do. ``cases`` measures only the first of them.
    """

    def __init__(self, measurement: Module, rows: Sequence[tuple[Any, ...]], *, reuse: bool = False, cases: int | None = None,
                 most: int = MOST, place: Callable[[float, float], float] | None = None, **meanings: str) -> None:
        contract, inputs = measurement.manifest.contract, tuple(map(tuple, rows))
        if set(map(len, inputs)) != {len(contract.inputs) + len(contract.slots)}:
            raise ValueError("training row arity differs from contract")
        if reuse and (measurement.manifest.effects != frozenset() or contract.slots):
            raise ValueError("observation reuse requires known empty effects and no slots")
        # In the order in which the kernel reads them (`VectorsHeld`).
        self.caller = (partial(invoke_snapshot, contract) if reuse else invoke_scoped, measurement, inputs, *FLOATS, None, None, place)
        self.once = reuse
        self._measurement, self._contract, self._cases = measurement, contract, len(inputs) if cases is None else cases
        self._most, self._meanings = min(most, MOST), meanings

    def measured(self) -> MeasuredVectors:
        """The vectors of the cases, kept in the kernel."""
        found = called(native.required("vectors").measure_vectors, self._cases, self._most, self.caller, **self._meanings)
        if self.once:
            check_snapshot(self._measurement, self._contract)
        return found
