"""Batch replay of default working-memory residency across byte budgets."""

from __future__ import annotations

from array import array
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass

from nca import native
from nca.memory.keeping import Access, Key


@dataclass(frozen=True)
class ResidencyReport:
    """Read count and miss counts in the requested budget order."""

    reads: int
    misses: tuple[int, ...]


class ResidencyReplay:
    """Replay an ordered trace from empty residency with immutable encoded page sizes.

    A write admits or touches a page. A read misses if the page is absent before
    its touch. After each touch, evict the oldest entries until the bytes fit
    and the optional shared resident entry limit is met.
    Use individually trimmed durable reads without prefetch, expiry or spare
    headroom. A bulk `WorkingMemory.recent` read trims once at the end.
    Supply encoded byte sizes for every page and keep their sum within signed i64.
    """

    def __init__(self, sizes: Mapping[Key, int], budgets: Sequence[int], *,
                 resident_entries: int | None = None) -> None:
        if resident_entries is not None and (type(resident_entries) is not int or resident_entries < 0):
            raise ValueError("resident_entries must be a nonnegative integer or None")
        keys = tuple(sizes)
        self._entries = len(keys) if resident_entries is None else min(resident_entries, len(keys))
        if any(type(sizes[key]) is not int or sizes[key] < 0 for key in keys):
            raise ValueError("page sizes must be nonnegative integer byte counts")
        budget_bytes = tuple(budgets)
        if any(type(budget) is not int or budget < 0 for budget in budget_bytes):
            raise ValueError("budgets must be nonnegative integer byte counts")
        order = sorted(range(len(budget_bytes)), key=budget_bytes.__getitem__)
        self._positions = tuple(sorted(range(len(order)), key=order.__getitem__))
        self._pages = {key: index for index, key in enumerate(keys)}
        self._sizes = array("q", (sizes[key] for key in keys))
        self._budgets = array("q", (budget_bytes[index] for index in order))
        kernel = native.load("residency")
        if kernel is None:
            raise ImportError("residency replay requires the native Elisa extension")
        self._kernel = kernel

    def run(self, accesses: Iterable[Access]) -> ResidencyReport:
        """Use the keys and write flags in a log. Recorded hit flags are ignored."""
        trace = array("q")
        for access in accesses:
            page = self._pages[access.channel, access.address]
            trace.append(~page if access.wrote else page)
        return self.run_encoded(trace)

    def run_encoded(self, trace: array[int] | memoryview) -> ResidencyReport:
        """Use a contiguous signed 64-bit buffer, with page codes in mapping order.

        A read is the zero-based page code. A write is its bitwise complement.
        """
        misses = array("q", [0]) * len(self._budgets)
        reads: int = self._kernel.replay(self._sizes, trace, self._budgets, misses, self._entries)
        return ResidencyReport(reads, tuple(misses[index] for index in self._positions))


def hindsight_into(written: array[int] | memoryview, steps: array[int] | memoryview,
                   trace: array[int] | memoryview, end: int, output: array[int] | memoryview) -> int:
    """Write native paging lessons and return the number of populated rows.

    All buffers use contiguous signed 64-bit integers. Each page code indexes
    its writing step in written. Trace codes follow ResidencyReplay.run_encoded.
    Supply one nondecreasing step per access through end. Writing and access
    steps must be nonnegative, with no access before its page was written.

    Reserve nine output cells per access in disjoint storage. Each row holds
    the writing step, prior read count, four latest read steps (newest first,
    zero padded), start of the wait, duration and a known flag. Completed
    intervals appear in read order. Final censored intervals follow in order
    of first access. Keep buffers exclusive to this call.
    """
    kernel = native.load("residency")
    if kernel is None:
        raise ImportError("packed hindsight requires the native Elisa extension")
    count: int = kernel.lessons(written, steps, trace, end, output)
    return count
