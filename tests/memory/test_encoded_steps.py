"""Steps and reads that are given as packed bytes, against single steps and against the earlier store."""

from array import array
from collections.abc import Iterator
from pathlib import Path
from random import Random

import pytest

from sqlite_store import SqliteStore

from nca.memory import Codec, Guarded, IndexedStore, MemoryFull, Recent, Store, StoreConflict, WorkingMemory


@pytest.fixture
def stored(tmp_path: Path) -> Iterator[tuple[Path, Store]]:
    path = tmp_path / "store"
    store = Store(path, capacity_bytes=256)
    try:
        yield path, store
    finally:
        store.close()


@pytest.fixture
def reference(tmp_path: Path) -> Iterator[SqliteStore]:
    store = SqliteStore(tmp_path / "reference", capacity_bytes=256)
    try:
        yield store
    finally:
        store.close()


def pages(store: Store, names: tuple[str, ...]) -> tuple[object, ...]:
    """Everything that a store says of its channels."""
    return store.clock(), store.usage(), [(store.read(name, 0, 1000), [store.pinned(name, at) for at in range(50)])
                                          for name in names]


def encode_bytes(value: object) -> bytes:
    assert isinstance(value, bytes)
    return value


def test_guard_expires_shadow_pages_and_discounts_idle_steps(stored: tuple[Path, Store]) -> None:
    _, store = stored
    guard = Guarded(Recent(), window=2)
    memory = WorkingMemory({"x": 3}, store=store, codecs={"x": Codec(encode_bytes, bytes)},
                           resident_entries=1, keeping=guard)
    memory.write("x", b"a")
    memory.pin("x", 0)
    memory.advance()
    memory.write("x", b"b")
    memory.flush()
    assert memory.at("x", 0) == b"a"
    memory.advance_encoded(array("q", [-1, -1] * 4), b"")
    assert guard.misses == [0.125, 0.125]
    assert memory.at("x", 0) == b"a"
    memory.advance()
    assert guard.misses == [1.0625, 1.0625]


def test_live_encoded_steps_match_individual_advances(stored: tuple[Path, Store], tmp_path: Path) -> None:
    _, store = stored
    reference = Store(tmp_path / "separate", capacity_bytes=256)
    codec = Codec(encode_bytes, bytes)
    try:
        memories = [WorkingMemory({"first": 3, "local": 2, "second": None}, store=db,
                                  codecs={"second": codec, "first": codec}) for db in (store, reference)]
        batch, single = memories
        for memory in memories:
            memory.write("first", b"pin")
            memory.pin("first", 0)
            memory.advance()
            memory.write("first", b"old")
            memory.write("local", b"local", b"key")
            memory.scratch.note("temporary", 1, life=3)
            memory.advance()
        sizes, payload = array("q"), bytearray()
        rng = Random(72)
        for _ in range(36):
            for channel in ("first", "second"):
                if rng.random() < .25:
                    sizes.extend((-1, -1))
                    continue
                data = rng.randbytes(rng.randrange(6))
                key = rng.choice((None, b"", b"k"))
                single.write(channel, data, key)
                sizes.extend((len(data), -1 if key is None else len(key)))
                payload.extend(data + (key or b""))
            single.advance()
        assert batch.advance_encoded(sizes, bytes(payload)) == single.step
        assert pages(store, ("first", "second")) == pages(reference, ("first", "second"))
        assert batch.scratch.step == single.step and "temporary" not in batch.scratch
        assert batch.newest("local", b"key") is None
        assert batch.paging.resident_entries == 0
        assert batch.at("first", 0) == b"pin"
        for channel in ("first", "second"):
            width = 3 if channel == "first" else 50
            assert batch.recent(channel, width) == single.recent(channel, width)
            assert batch.newest(channel, b"") == single.newest(channel, b"")
    finally:
        reference.close()


def test_live_batch_failure_preserves_pending_state_clock_and_expiry(stored: tuple[Path, Store]) -> None:
    _, store = stored
    memory = WorkingMemory({"page": 2}, store=store, codecs={"page": Codec(encode_bytes, bytes)})
    memory.write("page", b"old")
    memory.scratch.note("note", 1, life=2)
    with pytest.raises(ValueError, match="flush"):
        memory.advance_encoded(array("q", [1, -1]), b"x")
    memory.advance()
    initial = pages(store, ("page",))
    with pytest.raises(MemoryFull):
        memory.advance_encoded(array("q", [1, -1, 257, -1]), b"x" * 258)
    for sizes, data in (([1], b"x"), ([-1, 0], b""), ([1, -2], b"x"), ([0, 0], b"x"), ([1, 1], b"x")):
        with pytest.raises(StoreConflict):
            memory.advance_encoded(array("q", sizes), data)
    assert pages(store, ("page",)) == initial
    assert memory.step == memory.scratch.step == 1 and "note" in memory.scratch
    assert memory.at("page", 0) == b"old"
    assert memory.advance_encoded(array("q", [1, -1]), b"x") == 2
    assert memory.at("page", 1) == b"x"
    store.write([], 3)
    with pytest.raises(StoreConflict):
        memory.advance_encoded(array("q", [1, -1, 2, -1]), b"xy")
    with pytest.raises(StoreConflict):
        memory.advance_encoded(array("q", [1, -1]), b"y")
    assert memory.step == 2 and store.read("page", 2) == []


def test_working_reads_match_at_for_pins_retention_and_pending_writes(stored: tuple[Path, Store]) -> None:
    _, store = stored
    store.write([("a", 0, b"pin", None), ("a", 1, b"expired", None), ("a", 4, b"live", None),
                 ("a", 7, b"future", None), ("b", 2, b"early", None), ("b", 4, b"", None)], 5)
    store.pin("a", 0, True)
    memory = WorkingMemory({"a": 2, "local": 5, "b": None}, store=store,
                           codecs=dict.fromkeys(("b", "a"), Codec(encode_bytes, bytes)), resident_bytes=16)
    memory.write("a", b"pending")
    memory.write("b", b"")
    requests = [(0, 1), (0, 0), (1, 2), (0, 4), (1, 4), (0, 5), (0, 7), (1, 5), (0, 5), (0, 4)]
    points = array("q", (cell for pair in requests for cell in pair))
    rows = array("q", [-1]) * (3 * len(requests))
    payload = bytearray(64)
    initial = pages(store, ("a", "b"))
    result = memory.read_encoded_into(points, rows, payload, resident_entries=4)
    assert result["clock"] == 5 and result["hits"] == 4 and result["fetches"] == 6
    assert pages(store, ("a", "b")) == initial
    assert memory.paging.resident_bytes == 7 and memory.paging.disk_reads == 0
    expected_rows, expected_payload = array("q"), bytearray()
    for index, (channel, address) in enumerate(requests):
        try:
            value = memory.at(("a", "b")[channel], address)
        except KeyError:
            continue
        assert isinstance(value, bytes)
        expected_payload.extend(value)
        expected_rows.extend((index, address, len(expected_payload)))
    assert rows[:3 * result["rows"]] == expected_rows
    assert payload[:result["bytes"]] == expected_payload


def test_working_reads_reject_stale_clock_and_keep_outputs_atomic(stored: tuple[Path, Store]) -> None:
    _, store = stored
    store.write([("a", 0, b"old", None)], 1)
    memory = WorkingMemory({"a": None}, store=store, codecs={"a": Codec(encode_bytes, bytes)}, resident_bytes=0)
    memory.write("a", b"new")
    rows, payload = array("q", [-1]) * 6, bytearray(b"!" * 6)
    points = array("q", [0, 0, 0, 1])
    with pytest.raises(BufferError):
        memory.read_encoded_into(points, rows, memoryview(payload)[:5], resident_entries=0)
    assert rows == array("q", [-1]) * 6 and payload == b"!!!!!!"
    store.write([], 2)
    with pytest.raises(StoreConflict):
        memory.read_encoded_into(points, rows, payload, resident_entries=0)
    assert rows == array("q", [-1]) * 6 and payload == b"!!!!!!"
    assert memory.at("a", 1) == b"new"


@pytest.mark.parametrize(("resident_bytes", "expected_hits"), [(4, 0), (5, 1), (None, 1)])
def test_working_cache_shares_budget_and_checks_extreme_addresses(
        stored: tuple[Path, Store], resident_bytes: int | None, expected_hits: int) -> None:
    _, store = stored
    lowest, highest = 0, 2**63 - 1
    store.write([("a", lowest, b"hidden", None), ("a", 1, b"ab", None)], highest)
    memory = WorkingMemory({"a": highest}, store=store, codecs={"a": Codec(encode_bytes, bytes)},
                           resident_bytes=resident_bytes)
    memory.write("a", b"new")
    rows, payload = array("q", [-1]) * 6, bytearray(4)
    result = memory.read_encoded_into(array("q", [0, lowest, 0, 1, 0, 1]), rows, payload, resident_entries=1)
    assert result == {"clock": highest, "rows": 2, "bytes": 4, "hits": expected_hits, "fetches": 3 - expected_hits}
    assert rows == array("q", [1, 1, 2, 2, 1, 4]) and payload == b"abab"
    assert memory.paging.resident_bytes == 3


@pytest.mark.parametrize(("slots", "hits"), [(1, 0), (2, 1)])
def test_snapshot_cache_only_uses_remaining_entry_slots(
        stored: tuple[Path, Store], slots: int, hits: int) -> None:
    _, store = stored
    store.write([("page", 0, b"", None)], 1)
    memory = WorkingMemory({"page": None}, store=store, codecs={"page": Codec(encode_bytes, bytes)},
                           resident_entries=slots)
    memory.write("page", b"")
    result = memory.read_encoded_into(array("q", [0, 0, 0, 0]), array("q", [0]) * 6, bytearray(1),
                                      resident_entries=8)
    assert result["hits"] == hits and result["fetches"] == 2 - hits
    assert memory.paging.resident_entries == 1


def test_packed_frames_match_the_earlier_store(reference: SqliteStore, tmp_path: Path) -> None:
    target = tmp_path / "channels"
    store = IndexedStore(target)
    initial = store.create_channels(1, 1, capacity_bytes=256)
    names = ("a", "μ")
    frames = array("q", [1, 2, 2, 4, 3, 4])
    groups = array("q", [0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 2, 3, 0, 1, 2, 4])
    pages = array("q", [1, 1, -1, 1, 2, 2, 2, 3, 4, 2, 4, 4])
    payload = b"abck"
    before = target.read_bytes()
    for table, index, value in (
        (frames, 4, 1), (frames, 1, 5), (groups, 12, 2), (groups, 13, 2),
        (groups, 12, 1), (pages, 2, -2), (pages, 5, 1),
        (pages, 9, -1), (pages, 10, 3), (pages, 11, 5),
    ):
        original = table[index]
        table[index] = value
        with pytest.raises(StoreConflict):
            store.write_frames_encoded(initial, 2, names, frames, groups, pages, payload)
        table[index] = original
        assert target.read_bytes() == before
    receipt = store.write_frames_encoded(initial, 2, names, frames, groups, pages, payload)
    assert receipt["generation"] == 1
    reference.write([("a", 1, b"a", None), ("μ", 1, b"b", b"")], 1)
    reference.write([("μ", 2, b"c", b"k"), ("a", 2, b"", b"")], 2, expire={"μ": 2, "a": 2})
    reference.write([], 3)
    assert receipt["clock"] == reference.clock() == 3
    for name in names:
        result = store.read_channel(name)
        assert (result["used"], result["capacity"]) == reference.usage()
        assert [(row["address"], row["bytes"]) for row in result["rows"]] == reference.read(name, 0, 3)
        for key in (b"", b"k"):
            rows = store.read_channel(name, key=key)["rows"]
            assert (rows[0]["address"] if rows else None) == reference.newest(name, key)


def test_packed_steps_match_the_earlier_store(reference: SqliteStore, tmp_path: Path) -> None:
    target = tmp_path / "steps"
    store = IndexedStore(target)
    receipt = store.create_channels(1, 1, capacity_bytes=256)
    names = ("a", "aμ", "aμb")
    limits = array("q", [0, 3, 1])
    sizes = array("q", [1, 0, 1, 1, 1, -1, -1, -1, 0, -1, -1, -1])
    for transaction in range(2, 6):
        start = receipt["clock"]
        previous = receipt
        receipt = store.advance_encoded(previous, transaction, names, limits, sizes, b"abkc")
        # The same two steps, written one at a time.
        for step, rows in enumerate(([("a", b"a", b""), ("aμ", b"b", b"k"), ("aμb", b"c", None)], [("aμ", b"", None)]), start):
            reference.write([(name, step, data, key) for name, data, key in rows], step + 1,
                            expire={name: step + 2 - limit for name, limit in zip(names, limits) if limit})
        assert receipt["clock"] == reference.clock() == start + 2
        assert receipt["generation"] == transaction - 1
        for name in names:
            result = store.read_channel(name)
            assert (result["used"], result["capacity"]) == reference.usage()
            assert [(row["address"], row["bytes"]) for row in result["rows"]] == reference.read(name, 0, start + 2)
    before = target.read_bytes()
    with pytest.raises(StoreConflict):
        store.advance_encoded(previous, 6, names, limits, sizes, b"abkc")
    with pytest.raises(BufferError):
        store.advance_encoded(receipt, 6, names, limits, sizes, b"abkc", staging_bytes=143)
    with pytest.raises(MemoryFull):
        store.advance_encoded(receipt, 6, ("a",), array("q", [0]), array("q", [1, -1, 256, -1]), bytes(257))
    for lengths, payload in (([-1, 0], b""), ([1], b"a"), ([2, -1], b"a"), ([0, -1], b"a")):
        with pytest.raises(StoreConflict):
            store.advance_encoded(receipt, 6, ("a",), array("q", [0]), array("q", lengths), payload)
    assert target.read_bytes() == before
