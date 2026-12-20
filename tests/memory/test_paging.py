"""One address for an entry wherever it lies: paged channels, the resident budget and the access log (§64.10)."""
import itertools
import json
from array import array
from collections.abc import Callable
from pathlib import Path
from random import Random

import pytest

from nca import native
from nca.effects import effect_scope, expert_scope
from nca.memory import Codec, Guarded, IndexedStore, MemoryFull, MemoryRecord, Recent, Store, StoreConflict, WorkingMemory

JSON = Codec(lambda item: json.dumps(item).encode(), json.loads)
BOTH = frozenset({"read", "write"})


def paged(path: Path, capacity: int | None = None, resident: int | None = 0, *,
          limit: int = 10**6, log: int = 0, resident_entries: int | None = None, spare: float = 0.0) -> WorkingMemory:
    store = Store(path, capacity_bytes=limit)
    return WorkingMemory({"seen": capacity, "plain": capacity}, store=store, codecs={"seen": JSON},
                         resident_bytes=resident, resident_entries=resident_entries, log=log, spare=spare)


def indexed_store(tmp_path: Path) -> IndexedStore:
    if native.load("indexed_pages") is None:
        pytest.skip("build indexed_pages to exercise native working memory")
    store = IndexedStore(tmp_path / "memory")
    store.create_channels(1, 1, capacity_bytes=10**6)
    return store


@pytest.mark.parametrize("indexed", [False, True])
@pytest.mark.parametrize("capacity, resident", list(itertools.product((None, 1, 3, 8), (0, 10, 40, None))))
def test_a_paged_channel_reads_what_an_unpaged_one_does_at_every_budget(
        tmp_path: Path, capacity: int | None, resident: int | None, indexed: bool) -> None:
    """read_after_moving_out and moved_out_differs_from_forgotten (64.10), against the channel held in RAM."""
    if indexed:
        store = indexed_store(tmp_path)
        memory = WorkingMemory({"seen": capacity, "plain": capacity}, store=store, codecs={"seen": JSON},
                               resident_bytes=resident)
    else:
        memory = paged(tmp_path / "m.sqlite", capacity, resident)
    random = Random(capacity or 0)
    pinned: set[int] = set()

    def same(read: Callable[[str], object]) -> None:
        results = []
        for channel in ("seen", "plain"):
            try:
                results.append(read(channel))
            except LookupError as error:
                results.append(type(error))
        assert results[0] == results[1]

    for _ in range(60):
        item = [memory.step, random.random()]
        for channel in ("seen", "plain"):
            memory.write(channel, item)
        for _ in range(4):
            step, age, steps = random.randrange(memory.step + 1), random.randrange(12), random.randrange(1, 9)
            same(lambda channel: memory.at(channel, step))
            same(lambda channel: memory.back(channel, age))
            same(lambda channel: memory.recent(channel, steps))
        if random.random() < 0.2:
            step = random.randrange(memory.step + 1)
            same(lambda channel: memory.pin(channel, step))
            pinned.add(step)
        if pinned and random.random() < 0.1:
            step = pinned.pop()
            for channel in ("seen", "plain"):
                memory.release(channel, step)
        memory.advance()
        if resident is not None:
            assert memory.paging.resident_bytes <= resident


def test_the_resident_budget_bounds_ram_and_everything_is_still_read(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite", resident=200, log=4)
    for step in range(500):
        memory.write("seen", {"step": step})
        memory.advance()
    assert memory.paging.resident_bytes <= 200 and memory.paging.resident_entries < 20
    memory.reader = "someone"
    for step in (0, 250, 499, 499):
        assert memory.at("seen", step) == {"step": step}
    assert memory.paging.disk_reads == 2 and memory.paging.disk_seconds > 0
    assert [(access.address, access.reader, access.resident) for access in memory.accesses] == [
        (0, "someone", False), (250, "someone", False), (499, "someone", True), (499, "someone", True)]
    assert [entry.step for entry in memory.recent("seen", 50)] == list(range(451, 501))[:-1]


def test_failed_range_read_preserves_residency_and_pending_writes(
        tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    memory = paged(tmp_path / "m.sqlite", resident=6)
    store = memory.store
    assert isinstance(store, Store)
    try:
        memory.write("seen", "x")
        memory.advance()
        memory.advance()
        memory.write("seen", "pending")
        assert memory.at("seen", 0) == "x"
        counters = (memory.paging.disk_reads, memory.paging.misses)

        def fail(channel: str, first: int, last: int | None = None) -> list[tuple[int, bytes]]:
            raise OSError("range read failed")

        with monkeypatch.context() as failing:
            failing.setattr(store, "read", fail)
            with pytest.raises(OSError, match="range read failed"):
                memory.recent("seen", 3)
            assert memory.paging.resident_bytes == 3 and memory.paging.resident_entries == 1
            assert memory.at("seen", 0) == "x"
        assert memory.at("seen", 2) == "pending"
        assert (memory.paging.disk_reads, memory.paging.misses) == counters
    finally:
        store.close()


def test_range_read_of_sparse_durable_history_returns_existing_entries_in_order(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite", resident=12)
    store = memory.store
    assert isinstance(store, Store)
    try:
        store.write([("seen", 2, b"2", None), ("seen", 999_999, b"3", None)], 1_000_000)
        memory = WorkingMemory({"seen": None}, store=store, codecs={"seen": JSON}, resident_bytes=12)
        assert memory.at("seen", 999_999) == 3
        memory.write("seen", 4)
        before = memory.paging.misses
        assert [(entry.step, entry.item) for entry in memory.recent("seen", 1_000_001)] == [
            (2, 2), (999_999, 3), (1_000_000, 4)]
        assert memory.paging.misses - before == 1
    finally:
        store.close()


def test_a_memory_opened_again_goes_on_from_its_step_with_all_it_held(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite")
    assert isinstance(memory.store, Store)
    for step in range(5):
        memory.write("seen", step, key=b"even" if step % 2 == 0 else b"odd")
        memory.advance()
    memory.write("seen", "unflushed")
    memory.flush()
    memory.store.close()
    again = paged(tmp_path / "m.sqlite")
    assert again.step == 5 and again.at("seen", 2) == 2 and again.at("seen", 5) == "unflushed"
    assert again.newest("seen", b"even") == 4 and again.newest("seen", b"odd") == 3
    assert again.newest("seen", b"never") is None
    with pytest.raises(ValueError):
        again.write("seen", "a second entry of step 5")


def test_the_newest_entry_of_a_key_is_found_while_its_channel_serves_it(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite", capacity=3)
    for channel in ("seen", "plain"):
        memory.write(channel, "first", key=b"k")
    assert memory.newest("seen", b"k") == memory.newest("plain", b"k") == 0
    for _ in range(3):
        memory.advance()
    assert memory.newest("seen", b"k") is None and memory.newest("plain", b"k") is None
    for channel in ("seen", "plain"):
        memory.write(channel, "again", key=b"k")
        assert memory.newest(channel, b"k") == 3


def test_forgetting_frees_the_store_and_a_full_store_refuses_and_writes_nothing(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite", capacity=2, limit=40)
    assert isinstance(memory.store, Store)
    for step in range(30):
        memory.write("seen", "0123456789")
        memory.advance()
    assert memory.store.usage() == (12, 40)
    unbounded = paged(tmp_path / "n.sqlite", limit=40)
    assert isinstance(unbounded.store, Store)
    for step in range(3):
        unbounded.write("seen", "0123456789")
        unbounded.advance()
    unbounded.write("seen", "0123456789")
    with pytest.raises(MemoryFull):
        unbounded.advance()
    assert unbounded.store.usage()[0] == 36 and unbounded.at("seen", 3) == "0123456789"


def test_records_and_channels_share_one_store_and_one_limit(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite", limit=300)
    assert isinstance(memory.store, Store)
    records = memory.store.records(read_effect="read", write_effect="write")
    with effect_scope(BOTH), expert_scope(BOTH):
        reference = records.append(MemoryRecord("observation", b"kept", "host@1", 0.0))
        memory.write("seen", "x" * 50)
        memory.advance()
        used = records.usage()[0]
        assert memory.store.usage() == (used + 52, 300) and records.get(reference).payload == b"kept"
        memory.write("seen", "x" * 300)
        with pytest.raises(MemoryFull):
            memory.flush()
        with pytest.raises(MemoryFull):
            records.append(MemoryRecord("observation", b"x" * 200, "host@1", 0.0))
        assert memory.at("seen", 0) == "x" * 50 and records.scan(limit=5) == ((1, reference),)


def test_codecs_need_a_store_and_a_channel() -> None:
    with pytest.raises(ValueError):
        WorkingMemory({"seen": None}, codecs={"seen": JSON})
    with pytest.raises(ValueError):
        WorkingMemory({"seen": None}).open("other", None, JSON)
    with pytest.raises(ValueError):
        WorkingMemory({"seen": None}, resident_bytes=-1)


def test_record_channels_resist_raw_operations_across_handles(tmp_path: Path) -> None:
    path = tmp_path / "m.sqlite"
    first = Store(path, capacity_bytes=4096)
    second = Store(path, capacity_bytes=4096)
    records = first.records(read_effect="read", write_effect="write")
    with effect_scope(BOTH), expert_scope(BOTH):
        parent = records.append(MemoryRecord("observation", b"parent", "host@1", 0.0))
        child = records.append(MemoryRecord("observation", b"child", "host@1", 0.0, parents=(parent,)))
        charge = first.usage()
        assert second.read("records", 1, 2) == []
        assert second.read_some("records", [1, 2]) == []
        second.forget("records", 3)
        second.pin("records", 1, True)
        with pytest.raises(ValueError, match="channel"):
            second.write([("records", 3, b"x", None)], 3)
        assert second.usage() == charge and second.clock() == 0
        with pytest.raises(ValueError, match="parent"):
            records.remove(parent)
        records.remove(child)
        records.remove(parent)
        assert first.usage()[0] == 0
        with pytest.raises(ValueError, match="channel"):
            second.write([("records", 4, b"x", None)], 4)
        assert records.append_position(MemoryRecord("observation", b"next", "host@1", 0.0))[0] == 3
    second.write([("plain", 1, b"x", None)], 2)
    with pytest.raises(ValueError, match="channel"):
        first.records(channel="plain", read_effect="read", write_effect="write")
    with pytest.raises(ValueError, match="clock"):
        first.write([], 1)
    assert first.clock() == 2
    first.close()
    second.close()


def test_failed_advance_preserves_scratch_and_all_channel_history(tmp_path: Path) -> None:
    store = Store(tmp_path / "m.sqlite", capacity_bytes=10)
    memory = WorkingMemory({"a": 2, "b": None}, store=store, codecs={"a": JSON, "b": JSON})
    memory.write("a", "12345678")
    memory.advance()
    memory.scratch.note("pending", 1, life=1)
    memory.write("b", "123456789")
    with pytest.raises(MemoryFull):
        memory.advance()
    assert memory.step == store.clock() == 1
    assert memory.scratch.read("pending") == 1 and memory.at("a", 0) == "12345678"
    assert memory.at("b", 1) == "123456789" and store.usage() == (10, 10)
    store.close()


def test_expiring_entries_fund_the_same_atomic_advance(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite", capacity=2, limit=4)
    assert isinstance(memory.store, Store)
    for step in range(5):
        memory.write("seen", "xx")
        memory.advance()
        assert memory.store.usage() == (4, 4) and memory.at("seen", step) == "xx"
    memory.store.close()


def test_paged_snapshots_pins_duplicate_writes_and_resident_limit(tmp_path: Path) -> None:
    path = tmp_path / "m.sqlite"
    memory = paged(path, capacity=2, resident=4)
    assert isinstance(memory.store, Store)
    original = [1]
    memory.write("seen", original, key=b"k")
    original.append(2)
    fetched = memory.at("seen", 0)
    assert isinstance(fetched, list)
    fetched.append(3)
    assert memory.recent("seen", 1)[0].item == [1]
    memory.pin("seen", 0)
    memory.advance()
    memory.write("seen", [2], key=b"k")
    memory.flush()
    with pytest.raises(ValueError):
        memory.write("seen", [3])
    memory.advance()
    memory.advance()
    assert memory.newest("seen", b"k") == 0
    memory.store.close()
    again = paged(path, capacity=2)
    assert isinstance(again.store, Store)
    assert again.at("seen", 0) == [1] and again.paging.resident_bytes == 0
    again.release("seen", 0)
    with pytest.raises(KeyError):
        again.at("seen", 0)
    assert again.store.usage()[0] == 0
    again.store.close()


def test_key_index_tracks_only_live_plain_entries_and_paged_drafts(tmp_path: Path) -> None:
    memory = paged(tmp_path / "m.sqlite", capacity=2)
    assert isinstance(memory.store, Store)
    for channel in ("seen", "plain"):
        memory.write(channel, 0, key=b"k")
        memory.pin(channel, 0)
    memory.advance()
    for step in range(1, 121):
        for channel in ("seen", "plain"):
            memory.write(channel, step, key=b"k" if step == 1 else bytes([step]))
        memory.advance()
    assert not memory._keys["seen"] and len(memory._keys["plain"]) == 2
    for channel in ("seen", "plain"):
        assert memory.newest(channel, b"k") == 0
        memory.release(channel, 0)
        assert memory.newest(channel, b"k") is None
    assert len(memory._key_at) == 1
    memory.store.close()


@pytest.mark.parametrize("slots", [0, 1, 7])
def test_empty_pages_obey_the_entry_limit(tmp_path: Path, slots: int) -> None:
    store = Store(tmp_path / "empty.sqlite", capacity_bytes=1000)
    try:
        memory = WorkingMemory({"seen": None}, store=store, codecs={"seen": Codec(lambda _: b"", bytes)},
                               resident_entries=slots, resident_bytes=0, log=4)
        for step in range(80):
            memory.write("seen", b"")
            memory.advance()
            assert memory.at("seen", 0) == b""
            assert len(memory._uses) == len(memory._resident) == memory.paging.resident_entries <= slots
            assert memory.paging.resident_bytes == 0 and len(memory._gone) <= 4
        assert memory.at("seen", 79) == b""
    finally:
        store.close()


def test_entry_only_budget_reserves_spare_slots(tmp_path: Path) -> None:
    memory = paged(tmp_path / "entries.sqlite", resident=None, resident_entries=4, spare=0.5)
    for step in range(5):
        memory.write("seen", step)
        memory.advance()
    assert memory.paging.resident_entries == 2
    assert memory.at("seen", 0) == 0
    with pytest.raises(ValueError, match="resident_entries"):
        WorkingMemory({}, resident_entries=-1)


def test_native_working_memory_reopens_without_sqlite(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    import sqlite3

    def unexpected(*args: object, **kwargs: object) -> None:
        pytest.fail("indexed working memory opened SQLite")

    monkeypatch.setattr(sqlite3, "connect", unexpected)
    store = indexed_store(tmp_path)

    def open_memory(client: IndexedStore) -> WorkingMemory:
        return WorkingMemory({"seen": 2, "local": 1}, store=client, codecs={"seen": JSON}, resident_bytes=0)

    memory = open_memory(store)
    stale = open_memory(store)
    stale.write("seen", 9)
    memory.write("seen", 0, key=b"")
    memory.pin("seen", 0)
    with pytest.raises(StoreConflict):
        stale.flush()
    assert stale.step == 0 and stale.at("seen", 0) == 9
    memory.advance()
    memory.write("local", 1)
    memory.scratch.note("note", 1, life=2)
    assert memory.advance_encoded(array("q", [1, -1, 1, 1]), b"12k") == 3
    assert "note" not in memory.scratch and not memory.recent("local", 1)
    memory.write("seen", 3)
    rows = array("q", [-1]) * 9
    payload = bytearray(3)
    result = memory.read_encoded_into(array("q", [0, 0, 0, 1, 0, 2, 0, 3]), rows, payload, resident_entries=1)
    assert result == dict(clock=3, rows=3, bytes=3, hits=1, fetches=3)
    assert rows.tolist() == [0, 0, 1, 2, 2, 2, 3, 3, 3] and payload == b"023"
    memory.flush()
    reopened = open_memory(IndexedStore(tmp_path / "memory"))
    assert reopened.step == 3 and reopened.at("seen", 3) == 3
    assert reopened.newest("seen", b"") == 0 and reopened.newest("seen", b"k") == 2
    reopened.release("seen", 0)
    assert reopened.newest("seen", b"") is None
    with pytest.raises(KeyError):
        reopened.at("seen", 0)


def test_empty_host_cache_preserves_scratch_and_policy_clocks(tmp_path: Path) -> None:
    store = indexed_store(tmp_path)
    memory = WorkingMemory({"seen": 3}, store=store, codecs={"seen": JSON}, resident_bytes=0)
    memory.scratch.note("short", 1, life=2)
    memory.scratch.note("long", 2, life=3)
    assert memory.advance_encoded(array("q", [1, -1] * 2), b"12") == 2
    assert "short" not in memory.scratch and memory.scratch.read("long") == 2

    guard = Guarded(Recent(), window=2)
    memory.keeping = guard
    assert memory.at("seen", 1) == 2
    assert memory.paging.resident_entries == 0
    assert memory.advance_encoded(array("q", [-1, -1]), b"") == 3
    assert "long" not in memory.scratch and guard.misses == [1.0, 1.0]
    assert memory.advance_encoded(array("q", [-1, -1] * 2), b"") == 5
    assert guard.misses == [0.25, 0.25]
    with pytest.raises(KeyError):
        memory.at("seen", 1)


def test_shared_native_store_tracks_record_changes_and_rejects_clock_drift(tmp_path: Path) -> None:
    path = tmp_path / "shared"
    store = Store(path, capacity_bytes=4096)
    memory = WorkingMemory({"seen": None}, store=store, codecs={"seen": JSON})
    records = store.records(read_effect="read", write_effect="write")
    with effect_scope(BOTH), expert_scope(BOTH):
        reference = records.append(MemoryRecord("item", b"body", "host", 0.0))
        assert memory.advance_encoded(array("q", [1, -1]), b"2") == 1
        assert memory.at("seen", 0) == 2
        assert records.get(reference).payload == b"body"
        pending = WorkingMemory({"seen": None}, store=store, codecs={"seen": JSON})
        pending.write("seen", 5)
        other = Store(path, capacity_bytes=4096)
        other.write([], 2)
        with pytest.raises(StoreConflict, match="clock"):
            pending.advance()
        assert pending.step == 1 and pending.at("seen", 1) == 5
        with pytest.raises(StoreConflict, match="clock"):
            memory.advance_encoded(array("q", [1, -1]), b"3")
        assert other.clock() == 2 and other.read("seen", 1) == []
        store.close()
        with pytest.raises(RuntimeError, match="closed"):
            records.get(reference)
        other.close()


@pytest.mark.parametrize("entry_limit, expected_hits", [(2, 0), (3, 1)])
def test_working_replay_respects_remaining_cache_and_pending_pages(
    tmp_path: Path, entry_limit: int, expected_hits: int,
) -> None:
    memory = WorkingMemory({"seen": 2}, store=indexed_store(tmp_path), codecs={"seen": JSON},
                           resident_bytes=4, resident_entries=entry_limit, log=8)
    memory.write("seen", 0)
    memory.pin("seen", 0)
    memory.advance()
    memory.advance_encoded(array("q", [1, -1, 1, -1]), b"12")
    assert memory.at("seen", 0) == 0
    memory.write("seen", 3)
    assert memory.paging.resident_entries == 2
    before = vars(memory.paging).copy(), list(memory.accesses)
    points = array("q", [0, 0, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3])
    rows, payload = array("q", [-1] * 18), bytearray(5)
    receipt, report = memory.read_and_replay_into(points, rows, payload, [4, 0, 4], resident_entries=8)
    assert payload == b"02233" and rows[-3:].tolist() == [-1] * 3
    assert receipt == dict(clock=3, rows=5, bytes=5, hits=2 + expected_hits, fetches=4 - expected_hits)
    assert report.reads == 5 and report.misses == (5 - 2 * expected_hits, 5, 5 - 2 * expected_hits)
    assert (vars(memory.paging), list(memory.accesses)) == before


def test_shared_batches_validate_inside_the_native_call(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    path = tmp_path / "shared"
    store = Store(path, capacity_bytes=4096)
    memory = WorkingMemory({"seen": None}, store=store, codecs={"seen": JSON})
    fixed = WorkingMemory({"seen": None}, store=IndexedStore(path), codecs={"seen": JSON})
    other = Store(path, capacity_bytes=4096)
    other.write([("seen", 0, b"7", None)], 0)
    points, rows, payload = array("q", [0, 0]), array("q", [-1] * 3), bytearray(b"!")

    def unexpected() -> None:
        pytest.fail("separate receipt inspection during packed operation")

    monkeypatch.setattr(store.store, "inspect", unexpected)
    with pytest.raises(StoreConflict):
        fixed.read_encoded_into(points, rows, payload, resident_entries=1)
    with pytest.raises(StoreConflict):
        fixed.read_and_replay_into(points, rows, payload, [1], resident_entries=1)
    assert rows.tolist() == [-1] * 3 and payload == b"!"
    result, report = memory.read_and_replay_into(points, rows, payload, [1], resident_entries=1)
    assert result["rows"] == report.reads == 1 and report.misses == (1,)
    assert memory.read_encoded_into(points, rows, payload, resident_entries=1)["rows"] == 1
    assert rows.tolist() == [0, 0, 1] and payload == b"7"
    assert memory.advance_encoded(array("q", [-1, -1]), b"") == 1
    other.write([], 2)
    rows[0], payload[0] = -1, 33
    with pytest.raises(StoreConflict):
        memory.read_encoded_into(points, rows, payload, resident_entries=1)
    with pytest.raises(StoreConflict):
        memory.read_and_replay_into(points, rows, payload, [1], resident_entries=1)
    assert rows.tolist() == [-1, 0, 1] and payload == b"!"
    with pytest.raises(StoreConflict):
        memory.advance_encoded(array("q", [1, -1]), b"9")
    assert memory.step == 1 and other.read("seen", 1) == []
    store.close()
    other.close()


def test_prefetch_reads_distinct_points_from_one_directory(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    store = Store(tmp_path / "pages", capacity_bytes=100)
    store.write([("seen", 0, b"", None), ("seen", 2, b"two", b"k"), ("seen", 9, b"nine", None)], 9)
    calls: list[int] = []
    select = store.store._kernel.read_selection

    def counted(*args: object) -> object:
        calls.append(1)
        return select(*args)

    monkeypatch.setattr(store.store._kernel, "read_selection", counted)
    assert store.read_some("seen", []) == []
    assert store.read_some("seen", [9, -1, 0, 1, 9, 5]) == [(0, b""), (9, b"nine")]
    assert calls == [1]
    with pytest.raises(ValueError):
        store.read_some("seen", [0, 1 << 63])
    old = store.store.inspect()
    store.write([("seen", 10, b"ten", None)], 10)
    with pytest.raises(StoreConflict):
        store.store._read_some(old, "seen", [9, 10])
    assert store.read_some("seen", [10, 2]) == [(2, b"two"), (10, b"ten")]
    store.close()
