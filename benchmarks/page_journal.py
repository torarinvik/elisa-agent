"""Advance a durable page history with three channels and a 65-step retention window."""

from __future__ import annotations

from array import array
from collections.abc import Callable
from functools import partial
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from typing import Literal

from nca.memory import Codec, PageFrame, PageJournal, WorkingMemory, replay_reads
from nca.memory import Store as SharedStore
from nca.memory.store import Store

CHANNELS = ("events", "notes", "observations")
WINDOW = 65
BATCH = 256
HISTORY_STEPS = 32_768
# Enough fresh batches for the CPU gate's warmup, checks and default samples.
BATCHES = 320
CAPACITY = len(CHANNELS) * WINDOW * 130


def fixture(start: int) -> list[PageFrame]:
    return [
        PageFrame(step, [(name, step, bytes([(step + index) % 256]) * 128,
                          b"k" + bytes([index]))
                         for index, name in enumerate(CHANNELS)],
                  dict.fromkeys(CHANNELS, step - WINDOW + 1))
        for step in range(start, start + BATCH)
    ]


def pack(frames: list[PageFrame]) -> tuple[array[int], array[int], array[int], bytes]:
    clocks, changes, pages = array("q"), array("q"), array("q")
    payload = bytearray()
    for frame in frames:
        for name, address, data, key in frame.rows:
            changes.extend((CHANNELS.index(name), 1, frame.expire[name], len(pages) // 3 + 1))
            payload.extend(data)
            encoded_end = len(payload)
            if key is not None:
                payload.extend(key)
            pages.extend((address, encoded_end, -1 if key is None else len(payload)))
        clocks.extend((frame.clock, len(changes) // 4))
    return clocks, changes, pages, bytes(payload)


def encoded() -> Callable[[], int]:
    """Write batches supplied as packed channel, frame, page and payload buffers."""
    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    Store(path, capacity_bytes=CAPACITY).close()
    journal = PageJournal(path)
    inputs = iter([pack(fixture(1 + batch * BATCH)) for batch in range(BATCHES)])

    def run() -> int:
        # Keep the store alive for all samples in the same process.
        frames, changes, pages, payload = next(inputs)
        if journal.write_encoded(CHANNELS, frames, changes, pages, payload) != frames[-2]:
            raise RuntimeError(f"wrong committed clock in {directory.name}")
        return BATCH

    return run


def labeled() -> Callable[[], int]:
    """Write the same history, including recurring conversion from Python frames."""
    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    Store(path, capacity_bytes=CAPACITY).close()
    journal = PageJournal(path)
    inputs = iter([fixture(1 + batch * BATCH) for batch in range(BATCHES)])

    def run() -> int:
        frames = next(inputs)
        if journal.write(frames) != frames[-1].clock:
            raise RuntimeError(f"wrong committed clock in {directory.name}")
        return BATCH

    return run


def encoded_reads() -> Callable[[], int]:
    """Read mixed point and range requests from a single durable snapshot."""
    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    store = Store(path, capacity_bytes=2_000_000)
    try:
        store.write([(name, address, bytes([address % 256]) * 128, None)
                     for name in CHANNELS for address in range(3072)], 3072)
        rng = Random(1904)
        requests = [(rng.randrange(len(CHANNELS)), first, first + rng.choice((0, 0, 1, 3, 8)))
                    for first in rng.choices(range(-10, 3090), k=8192)]
        expected_rows = array("q")
        expected_bytes = bytearray()
        for index, (name, first, last) in enumerate(requests):
            for address, encoded in store.read(CHANNELS[name], first, last):
                expected_bytes.extend(encoded)
                expected_rows.extend((index, address, len(expected_bytes)))
    finally:
        store.close()
    journal = PageJournal(path)
    ranges = array("q", (cell for request in requests for cell in request))
    rows = array("q", [-1]) * len(expected_rows)
    payload = bytearray(len(expected_bytes))
    expected = {"clock": 3072, "rows": len(rows) // 3, "bytes": len(payload)}
    assert journal.read_into(CHANNELS, ranges, rows, payload) == expected
    assert rows == expected_rows and payload == expected_bytes
    count = len(requests)

    def run() -> int:
        if journal.read_into(CHANNELS, ranges, rows, payload) != expected:
            raise RuntimeError(f"snapshot counts changed in {directory.name}")
        return count

    return run


def point_reads(resident_bytes: int, resident_entries: int, fetches: int, *,
                working: bool = False, indexed: bool = False, shared: bool = False,
                replay: Literal["separate", "fused"] | None = None) -> Callable[[], int]:
    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    pages = [bytes([address % 256]) * (32 + address % 5 * 24) for address in range(768)]
    if indexed:
        from nca.memory import ChannelState, IndexedStore

        client = IndexedStore(Path(directory.name) / "points")
        initial = client.create_channels(1, 1, capacity_bytes=1_000_000)
        receipt = client.write_frame(initial, 2, 767, [
            dict(name=name.encode(), writes=[dict(address=i, bytes=data, key=b"") for i, data in enumerate(pages)])
            for name in CHANNELS])
        states: list[ChannelState] = [dict(retention=768, pending=False, encoded=b"") for _ in CHANNELS]
    else:
        store = Store(path, capacity_bytes=1_000_000)
        try:
            store.write([(name, address, page, None) for name in CHANNELS
                         for address, page in enumerate(pages)], 767)
        finally:
            store.close()
    rng = Random(1904)
    count = 24_576
    requests = [(rng.randrange(len(CHANNELS)), rng.randrange(32) if rng.random() < .88 else rng.randrange(768))
                for _ in range(count)]
    points = array("q", (cell for request in requests for cell in request))
    expected_rows, expected_payload = array("q"), bytearray()
    for index, (_, address) in enumerate(requests):
        expected_payload.extend(pages[address])
        expected_rows.extend((index, address, len(expected_payload)))
    rows = array("q", [0]) * len(expected_rows)
    payload = bytearray(len(expected_payload))
    expected = {"clock": 767, "rows": count, "bytes": len(payload), "hits": count - fetches, "fetches": fetches}
    if not indexed:
        journal = PageJournal(path)
    memory = None
    if working:
        backend: IndexedStore | SharedStore | Store
        if shared:
            backend = SharedStore(Path(directory.name) / "points", capacity_bytes=1_000_000)
        else:
            backend = client if indexed else Store(path, capacity_bytes=1_000_000)
        memory = WorkingMemory(dict.fromkeys(CHANNELS, 768),
                               store=backend, resident_bytes=resident_bytes,
                               codecs=dict.fromkeys(CHANNELS, Codec(encode, bytes)))

    def run() -> int:
        if replay == "fused" and memory is not None:
            result, report = memory.read_and_replay_into(
                points, rows, payload, (resident_bytes, 0), resident_entries=resident_entries)
        elif replay == "fused":
            result, report = client.read_and_replay_into(
                receipt, CHANNELS, states, points, rows, payload, (resident_bytes, 0),
                resident_bytes=resident_bytes, resident_entries=resident_entries)
        elif indexed and memory is None:
            result = client.read_working_into(receipt, CHANNELS, states, points, rows, payload,
                                              resident_bytes=resident_bytes, resident_entries=resident_entries)
        elif memory is None:
            result = journal.read_cached_into(CHANNELS, points, rows, payload,
                                              resident_bytes=resident_bytes, resident_entries=resident_entries)
        else:
            result = memory.read_encoded_into(points, rows, payload, resident_entries=resident_entries)
        if replay == "separate":
            report = replay_reads(points, memoryview(rows)[:3 * result["rows"]], (resident_bytes, 0),
                                  resident_entries=resident_entries)
        if replay is not None:
            if report.reads != count or report.misses != (fetches, count):
                raise RuntimeError("replayed misses disagree with the indexed reader")
        if result != expected:
            raise RuntimeError(f"unexpected point read counts {result} in {directory.name}")
        return count

    run()
    assert rows == expected_rows and payload == expected_payload
    return run


def channel_points() -> Callable[[], int]:
    """Replay the working-memory trace through the indexed snapshot reader."""
    return point_reads(16_384, 768, 2_837, indexed=True)


def replayed_points() -> Callable[[], int]:
    """Read one indexed snapshot and immediately compare two residency budgets."""
    return point_reads(16_384, 768, 2_837, indexed=True, replay="separate")


def fused_points() -> Callable[[], int]:
    """Compare the same two policies inside the receipt-checked read."""
    return point_reads(16_384, 768, 2_837, indexed=True, replay="fused")


def indexed_working_replay() -> Callable[[], int]:
    return point_reads(16_384, 768, 2_837, indexed=True, working=True, replay="fused")


def shared_working_replay() -> Callable[[], int]:
    return point_reads(16_384, 768, 2_837, indexed=True, working=True, shared=True, replay="fused")


def cached_points() -> Callable[[], int]:
    """Replay hot and cold addresses at the reference LRU's 16 KiB budget."""
    return point_reads(16_384, 768, 2_837)


def uncached_points() -> Callable[[], int]:
    """Replay the same native point trace while bypassing residency."""
    return point_reads(0, 0, 24_576)


def working_points() -> Callable[[], int]:
    """Read through the live memory's retention policy and snapshot clock."""
    return point_reads(16_384, 768, 2_837, working=True)


def encode(value: object) -> bytes:
    assert isinstance(value, bytes)
    return value


def indexed_working_points() -> Callable[[], int]:
    return point_reads(16_384, 768, 2_837, indexed=True, working=True)


def indexed_working_steps() -> tuple[Callable[[], int], Callable[[], None]]:
    return working_steps(indexed=True)


def shared_working_points() -> Callable[[], int]:
    return point_reads(16_384, 768, 2_837, indexed=True, working=True, shared=True)


def shared_working_steps() -> tuple[Callable[[], int], Callable[[], None]]:
    return working_steps(shared=True)


def working_steps(*, indexed: bool = False, shared: bool = False) -> tuple[Callable[[], int], Callable[[], None]]:
    """Advance live working memory with three encoded channels per step."""
    directory = TemporaryDirectory()
    from nca.memory import IndexedStore

    store: IndexedStore | Store | SharedStore
    if shared:
        store = SharedStore(Path(directory.name) / "steps", capacity_bytes=CAPACITY)
    elif indexed:
        store = IndexedStore(Path(directory.name) / "steps")
        store.create_channels(1, 1, capacity_bytes=CAPACITY)
    else:
        store = Store(Path(directory.name) / "memory.sqlite", capacity_bytes=CAPACITY)
    memory = WorkingMemory(dict.fromkeys(CHANNELS, WINDOW), store=store, resident_bytes=0,
                           codecs=dict.fromkeys(CHANNELS, Codec(encode, bytes)))
    sizes = array("q", [128, 2]) * (BATCH * len(CHANNELS))
    payload = pack(fixture(0))[-1]

    def run() -> int:
        expected = memory.step + BATCH
        if memory.advance_encoded(sizes, payload) != expected or memory.scratch.step != expected:
            raise RuntimeError(f"wrong working-memory clock in {directory.name}")
        return BATCH

    def check() -> None:
        # A full batch repeats the 256-value cycle. Check absolute
        # addresses too, so a stale generation cannot match on bytes.
        if isinstance(store, IndexedStore):
            snapshot = store.read_channel(CHANNELS[0], payload=False)
            usage = (snapshot["used"], snapshot["capacity"])
        else:
            usage = store.usage()
        if usage != ((WINDOW - 1) * len(CHANNELS) * 130, CAPACITY):
            raise RuntimeError("incorrect retained working-memory usage")
        for index, name in enumerate(CHANNELS):
            if isinstance(store, IndexedStore):
                rows = [(row["address"], row["bytes"]) for row in store.read_channel(name)["rows"]]
            else:
                rows = store.read(name, 0, memory.step)
            expected = [(step, bytes([(step + index) % 256]) * 128)
                        for step in range(memory.step - WINDOW + 1, memory.step)]
            if rows != expected:
                raise RuntimeError(f"incorrect retained history for {name}")

    run()
    check()
    for index, name in enumerate(CHANNELS):
        if memory.at(name, BATCH - 1) != bytes([(BATCH - 1 + index) % 256]) * 128:
            raise RuntimeError(f"working memory could not retrieve the latest page for {name}")
    return run, check


def _history_inputs() -> tuple[array[int], bytes]:
    pages = HISTORY_STEPS * len(CHANNELS)
    return array("q", [16, -1]) * pages, b"x" * (16 * pages)


def shared_long_history() -> tuple[Callable[[], int], Callable[[], None]]:
    """Advance the public indexed store and verify retention through a fresh reader."""
    directory = TemporaryDirectory()
    path = Path(directory.name) / "history"
    store = SharedStore(path, capacity_bytes=4096)
    memory = WorkingMemory(dict.fromkeys(CHANNELS, WINDOW), store=store, resident_bytes=0,
                           codecs=dict.fromkeys(CHANNELS, Codec(encode, bytes)))
    sizes, payload = _history_inputs()

    def run() -> int:
        expected = memory.step + HISTORY_STEPS
        if memory.advance_encoded(sizes, payload) != expected or store.usage() != (3072, 4096):
            raise RuntimeError(f"unexpected retained history in {directory.name}")
        return HISTORY_STEPS

    def check() -> None:
        reader = SharedStore(path, capacity_bytes=4096)
        try:
            if reader.clock() != memory.step:
                raise RuntimeError("reopened history has the wrong clock")
            expected = [(step, b"x" * 16) for step in range(memory.step - WINDOW + 1, memory.step)]
            for name in CHANNELS:
                if reader.read(name, 0, memory.step) != expected:
                    raise RuntimeError(f"incorrect retained history for {name}")
        finally:
            reader.close()

    return run, check


def long_history() -> Callable[[], int]:
    """Measure one long packed sequence with a fixed 3 KiB retained history."""
    directory = TemporaryDirectory()
    path = Path(directory.name) / "memory.sqlite"
    store = Store(path, capacity_bytes=4096)
    journal = PageJournal(path)
    count = HISTORY_STEPS
    limits = array("q", [WINDOW]) * len(CHANNELS)
    sizes, payload = _history_inputs()
    clock = 0

    def run() -> int:
        nonlocal clock
        result = journal.advance_encoded(clock, CHANNELS, limits, sizes, payload)
        if result != clock + count or store.usage() != (3072, 4096):
            raise RuntimeError(f"unexpected retained history in {directory.name}")
        clock = result
        return count

    return run


def indexed_points() -> tuple[Callable[[], int], Callable[[], None]]:
    """One full permutation of 1,024 pages through the native indexed host interface."""
    from nca.memory import IndexedStore

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "indexed")
    store.create(1, 1, [dict(channel=1, address=i, bytes=bytes([i % 256]) * 128) for i in range(1024)])
    order = [(71 * i) % 1024 for i in range(1024)]
    pairs = array("Q", (value for address in order for value in (1, address)))
    ends = array("q", [0]) * len(order)
    data = bytearray(128 * len(order))
    expected = b"".join(bytes([address % 256]) * 128 for address in order)
    boundaries = array("q", range(128, len(expected) + 1, 128))

    def run() -> int:
        receipt = store.read_encoded_into(pairs, ends, data)
        if receipt["generation"] != 0 or receipt["entries"] != len(order):
            raise RuntimeError(f"unexpected snapshot in {directory.name}")
        return len(order)

    def check() -> None:
        if ends != boundaries or data != expected:
            raise RuntimeError("indexed snapshot read returned incorrect boundaries or bytes")

    return run, check


def forced_eviction() -> tuple[Callable[[], int], Callable[[], None]]:
    return record_eviction(forced=True)


def record_eviction(*, forced: bool = False, fixed: bool = False,
                    native_gate: Literal["records", "payloads", "slices"] | None = None) -> tuple[Callable[[], int], Callable[[], None]]:
    """Evict an ordered prefix with pending evidence, then replenish it."""
    from nca.effects import expert_scope
    from nca.memory import IndexedStore, MemoryRecord
    from nca.evidence import benchmark, evaluation
    from nca.planner import Given
    from nca.retention.eviction import evict
    from nca.retention.routes import ProtectedRoute, RouteCatalog
    from nca.retention.sampled import SampledGate
    from nca.retention.native import NativeReplay, PayloadCase, PayloadSlices
    from nca.retention.native_sampled import NativeSampledGate

    if native_gate and (not forced or fixed):
        raise ValueError("native gate reconstruction requires fresh forced eviction")

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "records")
    items = [MemoryRecord("item", bytes([i]) * 128, "host", i) for i in range(64)]
    references = tuple(item.ref for item in items)
    charges = [len(item.encode()) + len(item.ref) for item in items]
    store.create_channels(1, 1, capacity_bytes=sum(charges))
    channel = store.records(read_effect="read", write_effect="write")
    effects = frozenset({"read", "write"})
    with expert_scope(effects):
        channel.append_many(items)
    pending = references[::4]
    selected = list(range(36)) if forced else [i for i in range(48) if i % 4]
    kept = () if forced else pending[:12]
    catalog = sampler = None
    if forced:
        route = ProtectedRoute("root", ("item",), Given("item", 0), lambda item: ((), item), lambda a, b: a == b)
        claims = (evaluation("root", benchmark(references), [True] * len(items), "host", records=references),)
        catalog = RouteCatalog((route,), claims)
        if not native_gate:
            sampler = SampledGate(channel, claims, {"host"}, tolerance=0.5, confidence=0.5, seed=2, max_cases=len(items))
    target = sum(charges[i] for i in selected)
    expected = tuple(references[i] for i in selected)
    additions = [items[i] for i in selected]
    append = channel.bind_append(additions) if fixed else partial(channel.append_many, additions)
    replenish = None
    if sampler is not None:
        replenish = sampler.bind_add(claims) if fixed else partial(sampler.add, claims)
    requested = references + references
    cursor = len(items)

    def run() -> int:
        nonlocal cursor
        with expert_scope(effects):
            # Deletion retires case indices permanently. Include loading and
            # validating the next independent gate in the measured batch.
            gate = None
            if native_gate:
                replay = NativeReplay(capacity=128, max_cases=len(items))
                # No proposals run during eviction. Only route ownership is needed.
                owner = replay.route(replay.library(Path(directory.name) / "unused.so"))
                gate = NativeSampledGate(replay, tolerance=0.5, confidence=0.5, seed=2)
                if native_gate == "slices":
                    gate.add_attested(channel, claims, {"host"}, {"root": owner}, PayloadSlices(slice(None), slice(None)))
                elif native_gate == "payloads":
                    gate.add_attested(channel, claims, {"host"}, {"root": owner}, PayloadCase(lambda data: (data, data)))
                else:
                    gate.add_attested(channel, claims, {"host"}, {"root": owner}, lambda r: (r.payload, r.payload))
            result = evict(channel, requested, pending=pending, needed=target, forced=forced,
                           catalog=catalog, sampler=gate if gate is not None else sampler)
            if result.freed != target or result.kept != kept or result.removed != expected:
                raise RuntimeError("eviction changed the protected set or byte boundary")
            if gate is not None:
                if result.withdrawn != {"0": len(selected)} or result.unprotected != ("root",):
                    raise RuntimeError("incorrect native withdrawal report")
                if gate.unused(owner) != frozenset(range(len(selected), len(items))):
                    raise RuntimeError("native eviction changed the surviving cases")
            rows = append()
            if replenish is not None:
                if result.withdrawn != {"root": len(selected)} or result.unprotected != ("root",):
                    raise RuntimeError("forced eviction did not withdraw the selected evidence")
                replenish()
        for (position, reference), original in zip(rows, expected, strict=True):
            cursor += 1
            if position != cursor or reference != original:
                raise RuntimeError("replenishment changed a record identity or position")
        return len(rows)

    def check() -> None:
        order = [i for i in range(len(items)) if i not in selected] + selected
        if sampler is not None and sampler.unused("root") != frozenset(references):
            raise RuntimeError("sampler did not recover the replenished evidence")
        with expert_scope(effects):
            replay = channel.replay(limit=len(items) + 1)
            if channel.usage() != (sum(charges), len(items)) or len(replay) != len(items):
                raise RuntimeError(f"incorrect capacity accounting in {directory.name}")
            for (_, reference, record), i in zip(replay, order, strict=True):
                if reference != references[i] or record != items[i]:
                    raise RuntimeError("eviction changed a retained record")

    return run, check


native_forced_eviction = partial(record_eviction, forced=True, native_gate="records")
sliced_forced_eviction = partial(record_eviction, forced=True, native_gate="slices")
payload_forced_eviction = partial(record_eviction, forced=True, native_gate="payloads")
fixed_eviction = partial(record_eviction, fixed=True)
fixed_forced_eviction = partial(record_eviction, fixed=True, forced=True)


def mixed_recall(kind: Literal["records", "payloads", "columns"]) -> tuple[Callable[[], int], Callable[[], None]]:
    """Read a full-page record followed by four passes over 64 smaller records."""
    from itertools import accumulate

    from nca.effects import expert_scope
    from nca.memory import IndexedStore, MemoryRecord

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "records")
    large = MemoryRecord("item", b"x" * 8192, "source", 1.0)
    small = [MemoryRecord("item", bytes([i]) * 64, "source", 2.0) for i in range(64)]
    store.create_channels(1, 1, capacity_bytes=1000000)
    with expert_scope(frozenset({"write"})):
        store.records(read_effect="read", write_effect="write").append_many([large, *small])
    channel = store.records(read_effect="read", write_effect="write", payload_bytes=len(large.encode()))
    items = (large, *small * 4)
    keys = tuple(item.ref for item in items)
    payloads = tuple(item.payload for item in items)
    data = b"".join(payloads)
    ends = tuple(accumulate(map(len, payloads)))
    result: object = None
    columns: list[tuple[bytes, array[int], bytes, array[int]] | None] = []

    def run() -> int:
        nonlocal result, columns
        with expert_scope(frozenset({"read"})):
            if kind == "records":
                result = tuple(channel.get_many(keys))
            elif kind == "payloads":
                result = tuple(channel.payload_pages(keys))
            else:
                columns = list(channel._payload_columns(keys, slice(None), slice(None), 0, 0))
        return len(keys)

    def check() -> None:
        if kind == "columns":
            start = 0
            for page in columns:
                if page is None:
                    raise RuntimeError("empty mixed recall projection")
                left, offsets, right, other = page
                stop = start + len(offsets)
                first = ends[start - 1] if start else 0
                if (tuple(offsets) != ends[start:stop] or offsets != other
                        or left != data[first:ends[stop - 1]] or left != right):
                    raise RuntimeError("incorrect projected payloads or offsets")
                start = stop
            if start == len(keys):
                return
        elif kind == "records":
            if result == items:
                return
        elif isinstance(result, tuple) and tuple(value for page in result for value in page) == payloads:
            return
        raise RuntimeError(f"incorrect mixed recall in {directory.name}")

    return run, check


mixed_records = partial(mixed_recall, "records")
mixed_payloads = partial(mixed_recall, "payloads")
mixed_columns = partial(mixed_recall, "columns")


def record_turnover_scalar() -> tuple[Callable[[], int], Callable[[], None]]:
    """Comparison control with two Python calls per replacement."""
    return record_turnover(batched=False)


def record_turnover(*, batched: bool = True) -> tuple[Callable[[], int], Callable[[], None]]:
    """Replace the oldest of 32 live records with the one currently absent."""
    from nca.effects import expert_scope
    from nca.memory import IndexedStore, MemoryRecord

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "records")
    items = [MemoryRecord("item", bytes([i]) * 128, "source", float(i)) for i in range(33)]
    references = [item.ref for item in items]
    charges = [len(item.encode()) + len(item.ref) for item in items]
    store.create_channels(1, 1, capacity_bytes=sum(charges))
    channel = store.records(read_effect="read", write_effect="write")
    effects = frozenset({"read", "write"})
    with expert_scope(effects):
        for item in items[:-1]:
            channel.append(item)
    oldest = 0

    def run() -> int:
        nonlocal oldest
        window = range(oldest, oldest + 16)
        requests = [(references[i % len(items)], items[(i + 32) % len(items)]) for i in window]
        with expert_scope(effects):
            if batched:
                results = channel.replace_many(requests)
            else:
                results = tuple((channel.remove(ref), *channel.append_position(item)) for ref, item in requests)
        for i, (released, position, reference) in zip(window, results, strict=True):
            if released != charges[i % len(items)] or position != i + 33 or reference != references[(i + 32) % len(items)]:
                raise RuntimeError("incorrect record removal charge or append identity")
        oldest += len(window)
        return len(window)

    def check() -> None:
        expected = [(i + 1, references[i % len(items)], items[i % len(items)]) for i in range(oldest, oldest + 32)]
        with expert_scope(effects):
            if channel.usage() != (sum(charges) - charges[(oldest - 1) % len(items)], 32):
                raise RuntimeError("record turnover changed capacity accounting")
            if channel.replay(limit=33) != tuple(expected):
                raise RuntimeError(f"incorrect retained records in {directory.name}")

    return run, check


def indexed_compaction() -> tuple[Callable[[], int], Callable[[], None]]:
    """Publish a fresh copy of the live generation after expiry and sparse replacement."""
    from nca.memory import IndexedStore, PageChange

    directory = TemporaryDirectory()
    source = IndexedStore(Path(directory.name) / "source")
    pages: list[PageChange] = [
        dict(channel=1, address=i, bytes=bytes([i % 256]) * 128) for i in range(1124)
    ]
    first = source.create(1, 1, pages)
    current = source.update(first, 2, [
        dict(channel=1, address=100, bytes=b"x" * 128, expire_before=True),
        dict(channel=1, address=600, bytes=b"y" * 128),
    ])
    live = range(100, 1124)
    expected = b"".join({100: b"x", 600: b"y"}.get(i, bytes([i % 256])) * 128 for i in live)
    size = 8192 + len(expected) + 16 + len(live) * 40
    pairs = array("Q", (word for i in live for word in (1, i)))
    ends = array("q", [0]) * len(live)
    boundaries = array("q", range(128, len(expected) + 1, 128))
    data = bytearray(len(expected))
    revision = 0
    destination: Path

    def run() -> int:
        nonlocal revision, destination
        revision += 1
        destination = Path(directory.name) / str(revision)
        if source.compact_to(destination, current, output_bytes=size) != current:
            raise RuntimeError("compaction changed the source receipt")
        return len(live)

    def check() -> None:
        copy = IndexedStore(destination)
        if destination.stat().st_size != size or current["entries"] != len(live):
            raise RuntimeError("compaction retained unexpected history")
        if copy.read_encoded_into(pairs, ends, data) != current or ends != boundaries or data != expected:
            raise RuntimeError("compaction changed live pages or boundaries")

    return run, check


def indexed_changes() -> tuple[Callable[[], int], Callable[[], None]]:
    """Replace the same three channels using the interactive dictionary API."""
    return _indexed_writes("dictionary")


def indexed_bound() -> tuple[Callable[[], int], Callable[[], None]]:
    """Freeze the two dictionary batches before timing repeated commits."""
    return _indexed_writes("bound")


def indexed_encoded() -> tuple[Callable[[], int], Callable[[], None]]:
    """Same commits as indexed_changes with prepacked rows and payload."""
    return _indexed_writes("packed")


def _indexed_writes(source: Literal["dictionary", "bound", "packed"]) -> tuple[Callable[[], int], Callable[[], None]]:
    from nca.memory import IndexedStore, PageChange

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "indexed")
    points = [(channel, index) for channel in range(3) for index in range(256)]
    payloads = [b"".join(bytes([(i + c + phase) % 256]) * 128 for c, i in points) for phase in range(2)]
    metadata = array("Q", (value for k, (c, i) in enumerate(points, 1) for value in (c, i, k * 128, 0)))
    if source == "packed":
        receipt = store.create_encoded(1, 1, metadata, payloads[0])
    else:
        rows: list[list[PageChange]] = [
            [dict(channel=c, address=i, bytes=payload[k * 128:(k + 1) * 128])
             for k, (c, i) in enumerate(points)] for payload in payloads]
        receipt = store.create(1, 1, rows[0])
        if source == "bound":
            commits = [store.bind_update(batch) for batch in rows]
    pairs = array("Q", (value for point in points for value in point))
    ends = array("q", [0]) * len(points)
    data = bytearray(len(points) * 128)
    expected = array("q", range(128, len(data) + 1, 128))

    def run() -> int:
        nonlocal receipt
        clock = receipt["clock"] + 1
        if source == "packed":
            receipt = store.update_encoded(receipt, clock + 1, metadata, payloads[clock % 2], clock=clock)
        elif source == "bound":
            receipt = commits[clock % 2](receipt, clock + 1, clock)
        else:
            receipt = store.update(receipt, clock + 1, rows[clock % 2], clock=clock)
        if receipt["generation"] != clock or receipt["clock"] != clock or receipt["entries"] != len(points):
            raise RuntimeError(f"unexpected indexed commit in {directory.name}")
        return len(points)

    def check() -> None:
        if store.read_encoded_into(pairs, ends, data) != receipt or ends != expected or data != payloads[receipt["clock"] % 2]:
            raise RuntimeError("indexed commit did not preserve all values and boundaries")

    return run, check


def channel_frames() -> tuple[Callable[[], int], Callable[[], None]]:
    """Commit the packed journal control directly to a native named store."""
    from nca.memory import IndexedStore

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "channels")
    receipt = store.create_channels(1, 1, capacity_bytes=CAPACITY)
    inputs = iter([pack(fixture(1 + batch * BATCH)) for batch in range(BATCHES)])

    def run() -> int:
        nonlocal receipt
        frames, groups, pages, payload = next(inputs)
        receipt = store.write_frames_encoded(
            receipt, receipt["transaction"] + 1, CHANNELS, frames, groups, pages, payload)
        if receipt["clock"] != frames[-2]:
            raise RuntimeError(f"wrong committed clock in {directory.name}")
        return BATCH

    def check() -> None:
        last = receipt["clock"]
        for index, name in enumerate(CHANNELS):
            result = store.read_channel(name)
            if result["receipt"] != receipt or result["used"] != CAPACITY:
                raise RuntimeError("channel transaction changed clock or logical charge")
            expected = [(step, bytes([(step + index) % 256]) * 128)
                        for step in range(last - WINDOW + 1, last + 1)]
            if [(row["address"], row["bytes"]) for row in result["rows"]] != expected:
                raise RuntimeError("channel transaction changed retained pages")

    return run, check


def channel_steps() -> tuple[Callable[[], int], Callable[[], None]]:
    """Run the working_steps input directly through the named native store."""
    from nca.memory import IndexedStore

    directory = TemporaryDirectory()
    store = IndexedStore(Path(directory.name) / "steps")
    receipt = store.create_channels(1, 1, capacity_bytes=CAPACITY)
    limits = array("q", [WINDOW]) * len(CHANNELS)
    sizes = array("q", [128, 2]) * (BATCH * len(CHANNELS))
    payload = pack(fixture(0))[-1]

    def run() -> int:
        nonlocal receipt
        previous = receipt
        receipt = store.advance_encoded(previous, previous["transaction"] + 1, CHANNELS, limits, sizes, payload)
        if receipt["clock"] != previous["clock"] + BATCH:
            raise RuntimeError(f"wrong working-memory clock in {directory.name}")
        return BATCH

    def check() -> None:
        clock = receipt["clock"]
        for index, name in enumerate(CHANNELS):
            result = store.read_channel(name)
            if result["receipt"] != receipt or result["used"] != (WINDOW - 1) * len(CHANNELS) * 130:
                raise RuntimeError("unexpected working-memory charge or snapshot")
            expected = [(step, bytes([(step + index) % 256]) * 128)
                        for step in range(clock - WINDOW + 1, clock)]
            if [(row["address"], row["bytes"]) for row in result["rows"]] != expected:
                raise RuntimeError("working-memory step changed retained pages")

    return run, check
