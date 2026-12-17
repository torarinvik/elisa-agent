"""Replay a fixed mixed-size, multi-channel paging trace across byte budgets."""

from __future__ import annotations

import random
from array import array
from collections import OrderedDict
from collections.abc import Callable, Sequence

from nca.memory.keeping import Access, Key


def fixture() -> tuple[dict[Key, int], tuple[int, ...], list[Access], array[int]]:
    rng = random.Random(3692)
    sizes: dict[Key, int] = {}
    trace: list[Access] = []
    encoded = array("q")
    pages: list[Key] = []
    for step in range(8192):
        channel = ("events", "notes", "observations")[step % 3]
        page = (channel, step)
        sizes[page] = rng.choice((48, 128, 512, 2048, 8192))
        pages.append(page)
        trace.append(Access(step, *page, None, True, wrote=True))
        encoded.append(~step)
        for _ in range(12):
            history = rng.choice((16, 128, 512, 4096))
            index = step - rng.randrange(min(step + 1, history))
            trace.append(Access(step, *pages[index], None, False))
            encoded.append(index)
    return sizes, (4096, 65536, 32768, 262144, 1048576, 4194304), trace, encoded


def reference(sizes: Sequence[int], trace: Sequence[int], budget: int, entries: int | None = None) -> int:
    """Simulate one byte budget with explicit admissions and evictions."""
    resident: OrderedDict[int, int] = OrderedDict()
    used = misses = 0
    for token in trace:
        page = token if token >= 0 else ~token
        if page in resident:
            resident.move_to_end(page)
            continue
        misses += token >= 0
        size = sizes[page]
        resident[page] = size
        used += size
        while used > budget or (entries is not None and len(resident) > entries):
            _, removed = resident.popitem(last=False)
            used -= removed
    return misses


def _workload(*, encoded: bool, entries: int | None = None) -> Callable[[], int]:
    from nca.memory.replay import ResidencyReplay

    sizes, budgets, trace, packed = fixture()
    replay = ResidencyReplay(sizes, budgets, resident_entries=entries)
    weights = tuple(sizes.values())
    expected = tuple(reference(weights, packed, budget, entries) for budget in budgets)
    reads = sum(token >= 0 for token in packed)

    def run() -> int:
        report = replay.run_encoded(packed) if encoded else replay.run(trace)
        if report.misses != expected or report.reads != reads:
            raise RuntimeError("residency replay disagrees with explicit eviction")
        return len(packed)

    return run


def labeled() -> Callable[[], int]:
    """Charge conversion from labeled observations on each invocation."""
    return _workload(encoded=False)


def encoded() -> Callable[[], int]:
    """Run directly on trace buffers recorded by the caller."""
    return _workload(encoded=True)


def bounded() -> Callable[[], int]:
    """Replay the byte-budget sweep with an additional resident entry cap."""
    return _workload(encoded=True, entries=256)


def lessons() -> Callable[[], int]:
    """Extract waits and prior-use histories from the same paging trace."""
    from nca.memory import hindsight, hindsight_into

    sizes, _, accesses, trace = fixture()
    written = array("q", (key[1] for key in sizes))
    steps = array("q", (access.step for access in accesses))
    end = steps[-1] + 1
    output = array("q", [0]) * (9 * len(trace))
    expected = array("q")
    for lesson in hindsight(accesses, end):
        use = lesson.use
        expected.extend((use.written, use.reads, *use.last, *([0] * (4 - len(use.last))),
                         lesson.since, lesson.wait, int(lesson.known)))
    count = len(expected) // 9

    def run() -> int:
        if hindsight_into(written, steps, trace, end, output) != count:
            raise RuntimeError("unexpected paging lesson count")
        return len(trace)

    run()
    if output[:len(expected)] != expected:
        raise RuntimeError("packed paging lessons disagree with the access log")
    return run


def groups() -> tuple[Callable[[], int], Callable[[], None]]:
    """Rank partners in a bounded read history against the interactive policy."""
    from itertools import groupby

    from nca.memory import Groups

    sizes, _, accesses, trace = fixture()
    steps = array("q", (access.step for access in accesses))
    policy: Groups[int] = Groups(items=2048, least=2, share=0.1)
    for _, step in groupby(zip(steps, trace, strict=True), key=lambda pair: pair[0]):
        policy.together([page for _, page in step if page >= 0])
    expected = array("q")
    for page in range(len(sizes)):
        row = policy.of(page)
        expected.extend(row)
        expected.extend([-1] * (policy.partners - len(row)))
    links = len(expected) - expected.count(-1)
    output = array("q", [-1]) * len(expected)

    def run() -> int:
        if policy.replay_into(steps, trace, output) != links:
            raise RuntimeError("unexpected number of partners")
        return len(trace)

    def check() -> None:
        if output != expected:
            raise RuntimeError("native partner ranking disagrees with the read history")

    return run, check
