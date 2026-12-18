"""Replay a fixed mixed-size, multi-channel paging trace across byte budgets."""

from __future__ import annotations

import random
from array import array
from collections import OrderedDict
from collections.abc import Callable, Sequence

from nca.memory.keeping import Access, Key, ReadTogether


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


def _sweep(*, capture: bool) -> Callable[[], int]:
    from nca.memory import ResidencyReplay, ResidencyTrace

    sizes, budgets, trace, packed = fixture()
    snapshot = ResidencyTrace(sizes, trace) if capture else None
    weights = tuple(sizes.values())
    reads = sum(token >= 0 for token in packed)
    policies = ((budgets, None), (budgets[::-1], 256))
    expected = [tuple(reference(weights, packed, budget, cap) for budget in limits)
                for limits, cap in policies]
    index = 0

    def run() -> int:
        nonlocal index
        limits, cap = policies[index]
        if snapshot is None:
            report = ResidencyReplay(sizes, limits, resident_entries=cap).run(trace)
        else:
            report = snapshot.run(limits, resident_entries=cap)
        if report.misses != expected[index] or report.reads != reads:
            raise RuntimeError("residency sweep disagrees with explicit eviction")
        index = 1 - index
        return len(packed)

    return run


def points() -> Callable[[], int]:
    """Resolve fresh journal points in Elisa, including all index construction."""
    return _points(capture=False)


def point_sweep() -> Callable[[], int]:
    """Charge one journal capture and both policy replays on each invocation."""
    return _points(capture=True)


def _points(*, capture: bool) -> Callable[[], int]:
    from nca.memory import ResidencyTrace, replay_points

    sizes, budgets, trace, packed = fixture()
    channels = {name: i for i, name in enumerate(dict.fromkeys(key[0] for key in sizes))}
    accesses = array("q")
    for item in trace:
        accesses.extend((channels[item.channel], ~item.address if item.wrote else item.address))
    weights = tuple(sizes.values())
    reads = sum(token >= 0 for token in packed)
    cases = []
    for keys, limits, cap in ((list(sizes), budgets, None), (list(reversed(sizes)), budgets[::-1], 256)):
        pages = array("q", (value for name, address in keys for value in (channels[name], address)))
        lengths = array("q", (sizes[key] for key in keys))
        expected = tuple(reference(weights, packed, budget, cap) for budget in limits)
        cases.append((pages, lengths, limits, cap, expected))
    index = 0

    def run() -> int:
        nonlocal index
        pages, lengths, limits, cap, expected = cases[index]
        index = 1 - index
        if capture:
            snapshot = ResidencyTrace.from_points(pages, lengths, accesses)
            for _, _, policy, entries, misses in cases:
                result = snapshot.run(policy, resident_entries=entries)
                if result.misses != misses or result.reads != reads:
                    raise RuntimeError("journal snapshot disagrees with explicit eviction")
            return 2 * len(packed)
        report = replay_points(pages, lengths, accesses, limits, resident_entries=cap)
        if report.misses != expected or report.reads != reads:
            raise RuntimeError("address replay disagrees with explicit eviction")
        return len(packed)

    return run


def captured() -> Callable[[], int]:
    """Reconfigure the policy each call against one fixed labeled snapshot."""
    return _sweep(capture=True)


def fresh() -> Callable[[], int]:
    """Charge the full conversion when both the log and policy are supplied each call."""
    return _sweep(capture=False)


def compact_lessons() -> Callable[[], int]:
    return lessons(compact=True)


def lessons(*, compact: bool = False) -> Callable[[], int]:
    """Extract waits and prior-use histories from the same paging trace."""
    from nca.memory import hindsight, hindsight_into

    sizes, _, accesses, trace = fixture()
    if compact:
        trace = array("i", trace)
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


def ranked_pages() -> tuple[ReadTogether, dict[Key, int], array[int], bytes, array[int], array[int]]:
    """Replay the common history once to freeze rankings for both controls."""
    from itertools import groupby

    from nca.memory import Groups

    sizes, _, accesses, trace = fixture()
    pages = tuple(sizes)
    channels = array("q", (("events", "notes", "observations").index(channel) for channel, _ in pages))
    eligible = bytes(page >= len(pages) // 2 and page % 5 != 0 for page in range(len(pages)))
    misses = array("q", (page for page in trace if page >= 0 and eligible[page]))
    policy = ReadTogether(Groups(items=2048, least=2, share=0.1))
    for step, batch in groupby(accesses, key=lambda access: access.step):
        policy.seen(step, [(a.channel, a.address) for a in batch if not a.wrote])
    width = policy.groups.partners
    rows = array("q", [-1]) * (width * len(pages))
    policy.groups.replay_into(array("q", (a.step for a in accesses)), trace, rows)
    return policy, sizes, channels, eligible, misses, rows


def prefetch() -> tuple[Callable[[], int], Callable[[], None]]:
    """Check same-channel reads at a fixed retention and residency boundary."""
    policy, sizes, channels, eligible, misses, rows = ranked_pages()
    pages = tuple(sizes)
    width = policy.groups.partners
    expected = array("q")
    for page in misses:
        selected = [peer for peer in policy.after(*pages[page]) if peer != page and eligible[peer]]
        expected.extend(selected)
        expected.extend([-1] * (width - len(selected)))
    count = len(expected) - expected.count(-1)
    output = array("q", [-1]) * len(expected)

    def run() -> int:
        if policy.prefetch_into(channels, eligible, rows, misses, output) != count or count == 0:
            raise RuntimeError("unexpected number of prefetch candidates")
        return len(misses)

    def check() -> None:
        if output != expected:
            raise RuntimeError("prefetch disagrees with ReadTogether")

    return run, check


def dependent() -> tuple[Callable[[], int], Callable[[], None]]:
    """Check dependent demand reads with oldest-first peer admission."""
    policy, sizes, channels, _, requests, rows = ranked_pages()
    pages = tuple(sizes)
    weights = array("q", sizes.values())
    budget, entries = 65536, 256
    held: OrderedDict[int, int] = OrderedDict()
    used = 0
    expected = array("q")
    for page in requests:
        if page in held:
            held.move_to_end(page)
            expected.append(0)
            continue
        peers = sorted(peer for peer in policy.after(*pages[page]) if peer not in held)
        expected.append(1 + len(peers))
        for fetched in [*peers, page]:
            held[fetched] = weights[fetched]
            used += weights[fetched]
        while used > budget or len(held) > entries:
            used -= held.popitem(last=False)[1]
    hits = expected.count(0)
    output = array("q", [-1]) * len(expected)

    def run() -> int:
        if policy.replay_into(channels, weights, rows, requests, output, budget=budget, entries=entries) != hits:
            raise RuntimeError("unexpected demand hit count")
        return len(requests)

    def check() -> None:
        if output != expected:
            raise RuntimeError("dependent prefetch disagrees with ordered eviction")

    return run, check
