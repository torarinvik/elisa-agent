"""Batch replay of default working-memory residency across byte budgets."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from types import ModuleType

from nca import native
from nca.memory.keeping import Access, Key


@dataclass(frozen=True)
class ResidencyReport:
    """Read count and miss counts in the requested budget order."""

    reads: int
    misses: tuple[int, ...]


def _pages(sizes: Mapping[Key, int]) -> tuple[dict[str, dict[int, int]], array[int]]:
    # Assign codes in source order, but avoid constructing a key tuple per access.
    pages: dict[str, dict[int, int]] = {}
    weights = array("q")
    for (channel, address), size in sizes.items():
        if type(size) is not int or size < 0:
            raise ValueError("page sizes must be nonnegative integer byte counts")
        if channel not in pages:
            pages[channel] = {}
        pages[channel][address] = len(weights)
        weights.append(size)
    return pages, weights


def _code_width(count: int) -> str:
    return "i" if count <= 1 << 31 and array("i").itemsize == 4 else "q"


def _encode(kernel: ModuleType, pages: dict[str, dict[int, int]], count: int,
            accesses: Iterable[Access]) -> array[int]:
    width = _code_width(count)
    encode = kernel.encode_compact if width == "i" else kernel.encode_wide
    iterator = iter(accesses)
    # Leave one slot to observe exhaustion without restarting a sized log.
    capacity = len(accesses) + 1 if type(accesses) is list or type(accesses) is tuple else 64
    trace = array(width, [0]) * capacity
    missing: list[object] = []
    start = 0
    while True:
        written = encode(iterator, pages, "channel", "address", "wrote", missing, memoryview(trace)[start:])
        if missing:
            if len(missing) != 2:
                raise RuntimeError("rebuild the residency extension for captured page labels")
            raise KeyError(tuple(missing))
        if written < 0:
            raise ValueError("page code does not fit the trace")
        start += written
        if start < len(trace):
            del trace[start:]
            return trace
        trace *= 2


def _kernel() -> ModuleType:
    kernel = native.load("residency")
    if kernel is None:
        raise ImportError("residency replay requires the native Elisa extension")
    return kernel


def _compact_trace(trace: array[int] | memoryview) -> bool:
    # Other integer sequences retain the wide binding's numeric conversion.
    return ((isinstance(trace, array) and trace.typecode == "i")
            or (isinstance(trace, memoryview) and trace.format == "i")) and trace.itemsize == 4


class _Policy:
    def __init__(self, count: int, budgets: Sequence[int], resident_entries: int | None) -> None:
        if resident_entries is not None and (type(resident_entries) is not int or resident_entries < 0):
            raise ValueError("resident_entries must be a nonnegative integer or None")
        self._entries = count if resident_entries is None else min(resident_entries, count)
        budget_bytes = tuple(budgets)
        if any(type(budget) is not int or budget < 0 for budget in budget_bytes):
            raise ValueError("budgets must be nonnegative integer byte counts")
        order = sorted(range(len(budget_bytes)), key=budget_bytes.__getitem__)
        self._positions = tuple(sorted(range(len(order)), key=order.__getitem__))
        self.budgets = array("q", (budget_bytes[index] for index in order))

    def replay(self, entry: Callable[..., int], *buffers: array[int] | memoryview) -> ResidencyReport:
        misses = array("q", [0]) * len(self.budgets)
        reads = entry(*buffers, self.budgets, misses, self._entries)
        return self.report(reads, misses)

    def replay_codes(self, kernel: ModuleType, sizes: array[int], trace: array[int] | memoryview) -> ResidencyReport:
        entry = kernel.replay_compact if _compact_trace(trace) else kernel.replay
        return self.replay(entry, sizes, trace)

    def report(self, reads: int, misses: array[int]) -> ResidencyReport:
        return ResidencyReport(reads, tuple(misses[index] for index in self._positions))


def replay_reads(points: array[int] | memoryview, rows: array[int] | memoryview,
                 budgets: Sequence[int], *, resident_entries: int | None = None) -> ResidencyReport:
    """Simulate cold LRU policies on successful reads from one snapshot.

    Pass the original signed 64-bit request pairs and only the populated
    (request index, address, cumulative byte end) triples. Missing requests
    have no row and do not count. Each returned page is an ordinary read,
    even when the original reader served it from pending state.
    """
    policy = _Policy(len(rows) // 3, budgets, resident_entries)
    return policy.replay(_kernel().replay_reads, points, rows)


def replay_points(points: array[int] | memoryview, sizes: array[int] | memoryview,
                  accesses: array[int] | memoryview, budgets: Sequence[int], *,
                  resident_entries: int | None = None) -> ResidencyReport:
    """Replay a fresh native address log without assigning dense page codes.

    Use signed 64-bit buffers. Each unique (channel index, address) pair
    in points corresponds to one byte count in sizes. Both fields are
    nonnegative. Access pairs use the same channel numbering and encode
    writes by complementing the address. The index lasts for one call.
    """
    policy = _Policy(len(sizes), budgets, resident_entries)
    return policy.replay(_kernel().replay_points, points, sizes, accesses)


class ResidencyTrace:
    """Capture one labeled log for repeated sweeps with different residency policies.

    Page codes and their size table stay together. Changes to the source
    mapping or log after construction do not affect the snapshot.
    """

    __slots__ = ("_kernel", "_sizes", "_trace")

    def __init__(self, sizes: Mapping[Key, int], accesses: Iterable[Access]) -> None:
        self._kernel = _kernel()
        pages, self._sizes = _pages(sizes)
        self._trace = _encode(self._kernel, pages, len(self._sizes), accesses)

    @classmethod
    def from_points(cls, points: array[int] | memoryview, sizes: array[int] | memoryview,
                    accesses: array[int] | memoryview) -> ResidencyTrace:
        """Snapshot signed 64-bit journal buffers using the layout of replay_points.

        Elisa resolves the directory once. All input buffers may be reused after return.
        """
        for buffer in (points, sizes, accesses):
            view = memoryview(buffer)
            if view.ndim != 1 or not view.c_contiguous or view.itemsize != 8 or view.format not in ("q", "l"):
                raise TypeError("journal buffers must be contiguous signed 64-bit vectors")
        snapshot = cls.__new__(cls)
        snapshot._kernel = _kernel()
        snapshot._sizes = array("q")
        snapshot._sizes.frombytes(memoryview(sizes).cast("B"))
        snapshot._trace = array(_code_width(len(sizes)), [0]) * (len(accesses) // 2)
        capture = (snapshot._kernel.capture_compact if _compact_trace(snapshot._trace)
                   else snapshot._kernel.capture_points)
        capture(points, snapshot._sizes, accesses, snapshot._trace)
        return snapshot

    def run(self, budgets: Sequence[int], *, resident_entries: int | None = None) -> ResidencyReport:
        """Start empty and return miss counts in the supplied budget order."""
        policy = _Policy(len(self._sizes), budgets, resident_entries)
        return policy.replay_codes(self._kernel, self._sizes, self._trace)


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
        self._pages, self._sizes = _pages(sizes)
        self._policy = _Policy(len(self._sizes), budgets, resident_entries)
        self._kernel = _kernel()

    def run(self, accesses: Iterable[Access]) -> ResidencyReport:
        """Use the keys and write flags in a log. Recorded hit flags are ignored."""
        return self.run_encoded(_encode(self._kernel, self._pages, len(self._sizes), accesses))

    def run_encoded(self, trace: array[int] | memoryview) -> ResidencyReport:
        """Use a contiguous signed 32- or 64-bit buffer, with page codes in mapping order.

        A read is the zero-based page code. A write is its bitwise complement.
        """
        return self._policy.replay_codes(self._kernel, self._sizes, trace)


def hindsight_into(written: array[int] | memoryview, steps: array[int] | memoryview,
                   trace: array[int] | memoryview, end: int, output: array[int] | memoryview) -> int:
    """Write native paging lessons and return the number of populated rows.

    Use contiguous signed 64-bit buffers, except that trace also accepts
    signed 32-bit codes without widening the buffer. Each page code indexes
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
    entry = kernel.lessons_compact if _compact_trace(trace) else kernel.lessons
    count: int = entry(written, steps, trace, end, output)
    return count
