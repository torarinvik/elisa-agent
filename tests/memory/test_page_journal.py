"""The native page journal and Python store share a durable format and accounting."""

import sqlite3
import subprocess
import sys
from array import array
from collections import OrderedDict
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from random import Random

import pytest

from nca import native
from nca.effects import effect_scope, expert_scope
from nca.memory import Codec, Guarded, MemoryFull, MemoryRecord, PageFrame, PageJournal, Recent, WorkingMemory, replay_reads
from nca.memory.store import Store


@pytest.fixture
def journal_path(tmp_path: Path) -> Iterator[tuple[Path, Store]]:
    if native.load("page_journal") is None:
        pytest.skip("native page journal unavailable or disabled")
    path = tmp_path / "journal.sqlite"
    store = Store(path, capacity_bytes=256)
    try:
        yield path, store
    finally:
        store.close()


def snapshot(path: Path) -> tuple[list[tuple], ...]:
    db = sqlite3.connect(path)
    try:
        return tuple(db.execute(query).fetchall() for query in (
            "SELECT * FROM store_meta", "SELECT * FROM channels ORDER BY name",
            "SELECT * FROM entries ORDER BY channel,address", "SELECT * FROM parents ORDER BY channel,parent,child"
        ))
    finally:
        db.close()


def test_journal_matches_store_with_pins_expiry_keys_and_empty_values(
        journal_path: tuple[Path, Store], tmp_path: Path) -> None:
    path, store = journal_path
    reference_path = tmp_path / "reference.sqlite"
    reference = Store(reference_path, capacity_bytes=256)
    try:
        for db in (store, reference):
            db.write([("pages", 0, b"pinned", b"k")], 0)
            db.pin("pages", 0, True)
        rng = Random(72)
        frames = []
        for step in range(1, 32):
            writes = [(name, step, rng.randbytes(rng.randrange(5)), key)
                      for name, key in (("pages", b""), ("å\x00", None), ("", b"\x00"))]
            if step % 3 == 0:
                # Retention discards this before checking for duplicate addresses.
                writes.append(("pages", step - 8, b"expired", None))
            frames.append(PageFrame(step, writes, {name: step - 4 for name, _, _, _ in writes}))
        for frame in frames:
            reference.write(frame.rows, frame.clock, expire=frame.expire)
        assert PageJournal(path).write(frames) == reference.clock()
        assert snapshot(path) == snapshot(reference_path)
        assert store.pinned("pages", 0) and store.newest("pages", b"") == 31
        assert store.read("å\x00", 0, 23) == []
        reopened = Store(path, capacity_bytes=256)
        try:
            assert reopened.clock() == 31 and reopened.usage() == reference.usage()
        finally:
            reopened.close()
    finally:
        reference.close()


def test_labeled_frames_group_interleaved_channels_in_each_generation(
        journal_path: tuple[Path, Store], tmp_path: Path) -> None:
    path, _ = journal_path
    reference_path = tmp_path / "reference.sqlite"
    reference = Store(reference_path, capacity_bytes=256)
    frames = [
        PageFrame(1, [(name, i, bytes([i]), key) for i in range(40)
                      for name, key in (("b", None), ("a", b""))], {"a": 0, "empty": 0}),
        PageFrame(1),
        PageFrame(2, expire={"b": 30}),
        PageFrame(3, [("a", 40, b"next", None), ("b", 41, b"last", b"x"),
                      ("a", 41, b"", b"")], {"b": 40, "a": 32}),
    ]
    try:
        for frame in frames:
            reference.write(frame.rows, frame.clock, expire=frame.expire)
        journal = PageJournal(path)
        assert journal.write(frames) == journal.write([]) == 3
        assert snapshot(path) == snapshot(reference_path)
    finally:
        reference.close()


def test_labeled_columns_reject_invalid_spans_and_duplicate_expiry(
        journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    kernel = native.load("page_journal")
    assert kernel is not None
    store.write([("a", 1, b"first", None)], 1)
    initial = snapshot(path)
    for frames, labels, cutoffs, pages in (
        ([2], [], [], []), ([2, -1, 0, 3, 0, 0], [], [], []),
        ([2, 0, -1, 3, 0, 0], [], [], []), ([2, 0, 0], [0], [], []),
        ([2, 1, 0], [-1], [2], []), ([2, 1, 0], [1], [2], []),
        ([2, 1, 0, 3, 3, 0], [0, 0, 0], [2, 3, 4], []),
        ([2, 0, 1], [0], [], [2, 1, -1]), ([2, 0, 1], [0], [], [2, 0, -2]),
    ):
        with pytest.raises(kernel.PageJournalError) as error:
            kernel.write_labeled(path.as_uri(), ["a"], frames, labels, cutoffs, pages, b"")
        assert error.value.variant == "InvalidFrame"
        assert snapshot(path) == initial


def test_journal_error_translation_covers_native_variants(journal_path: tuple[Path, Store]) -> None:
    journal = PageJournal(journal_path[0])
    expected = {
        "Database": sqlite3.OperationalError, "IncompatibleStore": ValueError,
        "InvalidFrame": ValueError, "Rewind": ValueError, "Capacity": MemoryFull,
        "ChannelKind": ValueError, "InconsistentCharge": ValueError,
        "OutputCapacity": BufferError, "ClockChanged": ValueError,
    }
    assert set(journal._kernel.PageJournalError.variants) == set(expected)
    for variant, exception in expected.items():
        with pytest.raises(exception) as failure:
            journal._raise(variant, sqlite3.SQLITE_BUSY if variant == "Database" else None)
        assert type(failure.value) is exception


def test_inconsistent_expiry_charge_rolls_back_batch(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    store.write([("pages", 1, b"first", None)], 1)
    with store._db:
        store._db.execute("UPDATE store_meta SET used=0")
    before = snapshot(path)
    with pytest.raises(ValueError, match="byte accounting"):
        PageJournal(path).write([PageFrame(2, [("new", 2, b"x", None)]),
                                 PageFrame(3, expire={"pages": 2})])
    assert snapshot(path) == before


def test_late_failure_rolls_back_earlier_inserts_and_expiry(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    store.write([("pages", 1, b"first", None)], 1)
    initial = snapshot(path)
    journal = PageJournal(path)
    first = PageFrame(2, [("pages", 2, b"next", b"k")], {"pages": 2})
    with pytest.raises(MemoryFull):
        journal.write([first, PageFrame(3, [("pages", 3, b"x" * 256, b"k")])])
    with pytest.raises(sqlite3.IntegrityError):
        journal.write([first, PageFrame(3, [("pages", 2, b"duplicate", None)])])
    with pytest.raises(ValueError, match="rewind"):
        journal.write([first, PageFrame(1)])
    assert snapshot(path) == initial
    assert journal.write([first]) == 2
    assert store.read("pages", 0, 2) == [(2, b"next")]


def test_journal_respects_record_channel_ownership_and_shared_capacity(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    records = store.records(channel="records", read_effect="read", write_effect="write")
    with effect_scope(frozenset({"read", "write"})), expert_scope(frozenset({"read", "write"})):
        record = MemoryRecord("observation", b"held", "host", 0.)
        ref = records.append(record)
        initial = snapshot(path)
        journal = PageJournal(path)
        with pytest.raises(ValueError, match="another kind"):
            journal.write([PageFrame(1, [("records", 8, b"wrong", None)], {"records": 8})])
        with pytest.raises(MemoryFull):
            journal.write([PageFrame(1, [("pages", 1, b"x" * 256, None)])])
        assert journal.write([PageFrame(1, expire={"records": 100})]) == 1
        assert snapshot(path)[1:] == initial[1:]
        assert records.get(ref) == record


def test_encoded_journal_preserves_empty_keys_and_checks_all_spans(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    journal = PageJournal(path)
    frames = array("q", [1, 1, 2, 2])
    groups = array("q", [0, 0, 0, 1, 0, 1, 1, 3])
    pages = array("q", [0, 2, -1, 1, 2, 2, 2, 3, -1])
    assert journal.write_encoded(("a",), frames, groups, pages, b"abx") == 2
    assert store.read("a", 0, 2) == [(1, b""), (2, b"x")]
    assert store.newest("a", b"") == 1
    initial = snapshot(path)
    for bad_frames, bad_groups, bad_pages in (
        ([2], groups, pages), ([2, -1, 2, 2], groups, pages),
        (frames, [0, 0, 0, 1, 1, 1, 1, 3], pages),
        (frames, groups, [0, 2, -1, 1, 0, 2, 2, 3, -1]),
        (frames, groups, [0, 2, -1, 1, 2, 2, 2, 4, -1]),
        (frames, groups, [0, 2, -1, 1, 2, 2, 2, 3, -2]),
    ):
        with pytest.raises(ValueError, match="invalid"):
            journal.write_encoded(("a",), array("q", bad_frames), array("q", bad_groups),
                                  array("q", bad_pages), b"abx")
        assert snapshot(path) == initial
    with pytest.raises(ValueError, match="invalid"):
        journal.write_encoded(("a", "a"), array("q", [2, 2]), array("q", [0, 1, 2, 0, 1, 0, 0, 0]),
                              array("q"), b"")
    assert snapshot(path) == initial


def test_journal_requires_an_existing_compatible_store(journal_path: tuple[Path, Store]) -> None:
    path, _ = journal_path
    absent = path.with_name("absent.sqlite")
    with pytest.raises(sqlite3.OperationalError):
        PageJournal(absent).write([])
    assert not absent.exists()
    db = sqlite3.connect(path)
    try:
        with db:
            db.execute("UPDATE store_meta SET version=3")
        initial = snapshot(path)
        with pytest.raises(ValueError, match="version 4"):
            PageJournal(path).write([PageFrame(1, [("data", 1, b"x", None)])])
        assert snapshot(path) == initial
    finally:
        db.close()


def test_journal_accepts_paths_with_uri_delimiters(journal_path: tuple[Path, Store]) -> None:
    path = journal_path[0].with_name("notes%section#one.sqlite")
    store = Store(path, capacity_bytes=8)
    try:
        assert PageJournal(path).write([PageFrame(1, [("", 1, b"x", None)])]) == 1
        assert store.read("", 1) == [(1, b"x")]
    finally:
        store.close()


def test_native_and_python_processes_serialize_shared_admission(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    writer = """
from pathlib import Path
from sys import argv
from nca.memory import MemoryFull, PageFrame, PageJournal

try:
    PageJournal(Path(argv[1])).write([PageFrame(0, [("native", 0, b"x" * 160, None)])])
except MemoryFull:
    raise SystemExit(1)
"""

    def write_native() -> bool:
        result = subprocess.run([sys.executable, "-c", writer, str(path)], capture_output=True, timeout=8)
        assert result.returncode in (0, 1) and not result.stderr, result.stderr
        return result.returncode == 0

    with ThreadPoolExecutor(1) as workers:
        native_write = workers.submit(write_native)
        python_written = True
        try:
            store.write([("python", 0, b"y" * 160, None)], 0)
        except MemoryFull:
            python_written = False
        assert native_write.result() != python_written
    assert store.usage() == (160, 256)
    _, channels, entries, _ = snapshot(path)
    assert len(channels) == len(entries) == 1


@pytest.mark.parametrize("encoded", [False, True])
def test_native_wait_for_writer_allows_python_to_release_its_lock(
        journal_path: tuple[Path, Store], encoded: bool) -> None:
    path, store = journal_path
    journal = PageJournal(path)

    def write() -> int:
        if encoded:
            return journal.write_encoded(("pages",), array("q", [1, 1]), array("q", [0, 0, 0, 1]),
                                         array("q", [1, 1, -1]), b"x")
        return journal.write([PageFrame(1, [("pages", 1, b"x", None)])])

    holder = sqlite3.connect(path)
    try:
        holder.execute("BEGIN IMMEDIATE")
        with ThreadPoolExecutor(1) as workers:
            pending = workers.submit(write)
            try:
                with pytest.raises(TimeoutError):
                    pending.result(timeout=0.1)
            finally:
                holder.commit()
            assert pending.result(timeout=2) == 1
    finally:
        holder.close()
    assert store.read("pages", 1) == [(1, b"x")]


def test_native_ranges_match_store_reads_and_preserve_unused_output(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    names = ("pages", "notes\x00", "", "records", "missing")
    store.write([("pages", 0, b"pin", None), ("pages", 1, b"gone", None)], 1)
    store.pin("pages", 0, True)
    PageJournal(path).write([PageFrame(7, [
        ("pages", 3, b"", None), ("pages", 5, b"\x00\xff", b"key"),
        (names[1], 0, b"notes", None), ("", -7, b"negative", None),
    ], {"pages": 3})])
    records = store.records(channel="records", read_effect="read", write_effect="write")
    with effect_scope(frozenset({"write"})), expert_scope(frozenset({"write"})):
        records.append(MemoryRecord("observation", b"typed", "host", 0.))
    requests = [(0, 0, 5), (0, 1, 1), (1, 0, 9), (2, -7, -1),
                (3, 0, 10), (4, 0, 12), (0, 3, 2), (0, 0, 5)]
    expected_rows: list[int] = []
    expected_payload = bytearray()
    for index, (channel, first, last) in enumerate(requests):
        for address, encoded in store.read(names[channel], first, last):
            expected_payload.extend(encoded)
            expected_rows.extend((index, address, len(expected_payload)))
    rows = array("q", [-1]) * (len(expected_rows) + 3)
    payload = bytearray(b"!" * (len(expected_payload) + 1))
    ranges = array("q", (value for request in requests for value in request))
    result = PageJournal(path).read_into(names, ranges, rows, payload)
    assert result == {"clock": 7, "rows": len(expected_rows) // 3, "bytes": len(expected_payload)}
    assert list(rows) == [*expected_rows, -1, -1, -1]
    assert payload == expected_payload + b"!"


def test_native_range_failure_keeps_buffers_intact(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    store.write([("pages", 1, b"one", None), ("pages", 2, b"two", None)], 2)
    journal = PageJournal(path)
    ranges = array("q", [0, 1, 2])
    for row_cells, byte_count in ((3, 6), (6, 5)):
        rows = array("q", [-1]) * row_cells
        payload = bytearray(b"!" * byte_count)
        with pytest.raises(BufferError, match="too small"):
            journal.read_into(("pages",), ranges, rows, payload)
        assert rows == array("q", [-1]) * row_cells
        assert payload == b"!" * byte_count
    rows = array("q", [-1]) * 6
    payload = bytearray(b"!" * 6)
    with pytest.raises(ValueError, match="invalid"):
        journal.read_into(("pages",), array("q", [0, 1, 2, 99, 1, 2]), rows, payload)
    assert rows == array("q", [-1]) * 6 and payload == b"!!!!!!"
    assert journal.read_into((), array("q"), array("q"), bytearray()) == {
        "clock": 2, "rows": 0, "bytes": 0,
    }


def test_native_reads_ignore_uncommitted_pages_and_report_the_snapshot_clock(
        journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    store.write([("pages", 1, b"a", None)], 1)
    writer = sqlite3.connect(path)
    try:
        writer.execute("BEGIN IMMEDIATE")
        writer.execute("INSERT INTO entries (channel,address,encoded) VALUES ('pages',2,?)", (b"b",))
        writer.execute("UPDATE channels SET position=2, used=2, entries=2 WHERE name='pages'")
        writer.execute("UPDATE store_meta SET clock=2, used=2")
        journal = PageJournal(path)
        rows, payload = array("q", [-1]) * 6, bytearray(b"!!")
        ranges = array("q", [0, 1, 2])
        assert journal.read_into(("pages",), ranges, rows, payload) == {"clock": 1, "rows": 1, "bytes": 1}
        assert payload == b"a!"
        writer.commit()
        assert journal.read_into(("pages",), ranges, rows, payload) == {"clock": 2, "rows": 2, "bytes": 2}
        assert rows == array("q", [0, 1, 1, 0, 2, 2]) and payload == b"ab"
    finally:
        writer.close()


def test_native_read_reopens_after_the_last_writer_closes(journal_path: tuple[Path, Store]) -> None:
    path = journal_path[0].with_name("closed.sqlite")
    store = Store(path, capacity_bytes=16)
    try:
        store.write([("pages", 0, b"durable", None)], 0)
    finally:
        store.close()
    rows, payload = array("q", [-1]) * 3, bytearray(7)
    assert PageJournal(path).read_into(("pages",), array("q", [0, 0, 0]), rows, payload) == {
        "clock": 0, "rows": 1, "bytes": 7,
    }
    assert rows == array("q", [0, 0, 7]) and payload == b"durable"


@pytest.mark.parametrize(("byte_limit", "entry_limit"), [(0, 0), (0, 2), (16, 1), (8, 3), (24, 8)])
def test_snapshot_cache_matches_reference_lru(
        journal_path: tuple[Path, Store], byte_limit: int, entry_limit: int) -> None:
    path, store = journal_path
    names = ("events", "observations", "")
    pages = {(channel, address): bytes([channel, address + 1]) * (address % 7)
             for channel in range(3) for address in range(-1, 10)}
    store.write([(names[channel], address, value, None)
                 for (channel, address), value in pages.items()], 9)
    rng = Random(910)
    requests = [(rng.randrange(3), rng.randrange(-1, 12)) for _ in range(480)]
    expected_rows, expected_payload = array("q"), bytearray()
    resident: OrderedDict[tuple[int, int], bytes] = OrderedDict()
    hits = 0
    for index, point in enumerate(requests):
        if point in resident:
            resident.move_to_end(point)
            hits += 1
        elif point in pages and entry_limit:
            value = pages[point]
            while resident and (len(resident) >= entry_limit
                                or sum(map(len, resident.values())) + len(value) > byte_limit):
                resident.popitem(last=False)
            if len(value) <= byte_limit:
                resident[point] = value
        if point in pages:
            expected_payload.extend(pages[point])
            expected_rows.extend((index, point[1], len(expected_payload)))
    rows = array("q", [-1]) * (len(expected_rows) + 3)
    payload = bytearray(len(expected_payload)) + b"!"
    points = array("q", (cell for request in requests for cell in request))
    result = PageJournal(path).read_cached_into(
        names, points, rows, payload, resident_bytes=byte_limit, resident_entries=entry_limit,
    )
    assert result == {"clock": 9, "rows": len(expected_rows) // 3, "bytes": len(expected_payload),
                      "hits": hits, "fetches": len(requests) - hits}
    if native.load("residency") is not None:
        returned = memoryview(rows)[:3 * result["rows"]]
        report = replay_reads(points, returned, [byte_limit], resident_entries=entry_limit)
        assert report.reads == result["rows"]
        assert report.misses == (result["rows"] - hits,)
    assert rows == expected_rows + array("q", [-1, -1, -1])
    assert payload == expected_payload + b"!"


def test_snapshot_cache_fails_atomically_and_does_not_reuse_old_data(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    store.write([("pages", 1, b"first", None)], 1)
    journal = PageJournal(path)
    valid = array("q", [0, 1, 0, 1])
    rows, payload = array("q", [-1]) * 6, bytearray(b"!" * 12)
    for names, points, output, expected in (
        (("pages",), array("q", [0, 1, 99, 1]), payload, ValueError),
        (("pages", "pages"), valid, payload, ValueError),
        (("pages",), valid, memoryview(payload)[:9], BufferError),
    ):
        with pytest.raises(expected):
            journal.read_cached_into(names, points, rows, output, resident_bytes=12, resident_entries=1)
        assert rows == array("q", [-1]) * 6 and payload == b"!" * 12
    assert journal.read_cached_into(("pages",), valid, rows, payload,
                                    resident_bytes=12, resident_entries=1)["hits"] == 1
    assert payload == b"firstfirst!!"
    writer = sqlite3.connect(path)
    try:
        with writer:
            writer.execute("UPDATE entries SET encoded=? WHERE channel='pages'", (b"other",))
    finally:
        writer.close()
    assert journal.read_cached_into(("pages",), valid, rows, payload,
                                    resident_bytes=12, resident_entries=1)["hits"] == 1
    assert payload == b"otherother!!"


def encode_bytes(value: object) -> bytes:
    assert isinstance(value, bytes)
    return value


def test_guard_expires_shadow_pages_and_discounts_idle_steps(journal_path: tuple[Path, Store]) -> None:
    _, store = journal_path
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


def test_live_encoded_steps_match_individual_advances(journal_path: tuple[Path, Store], tmp_path: Path) -> None:
    path, store = journal_path
    reference_path = tmp_path / "separate.sqlite"
    reference = Store(reference_path, capacity_bytes=256)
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
        assert snapshot(path) == snapshot(reference_path)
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


def test_live_batch_failure_preserves_pending_state_clock_and_expiry(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    memory = WorkingMemory({"page": 2}, store=store, codecs={"page": Codec(encode_bytes, bytes)})
    memory.write("page", b"old")
    memory.scratch.note("note", 1, life=2)
    with pytest.raises(ValueError, match="flush"):
        memory.advance_encoded(array("q", [1, -1]), b"x")
    memory.advance()
    initial = snapshot(path)
    with pytest.raises(MemoryFull):
        memory.advance_encoded(array("q", [1, -1, 257, -1]), b"x" * 258)
    for sizes, data in (([1], b"x"), ([-1, 0], b""), ([1, -2], b"x"), ([0, 0], b"x"), ([1, 1], b"x")):
        with pytest.raises(ValueError, match="invalid"):
            memory.advance_encoded(array("q", sizes), data)
    assert snapshot(path) == initial
    assert memory.step == memory.scratch.step == 1 and "note" in memory.scratch
    assert memory.at("page", 0) == b"old"
    assert memory.advance_encoded(array("q", [1, -1]), b"x") == 2
    assert memory.at("page", 1) == b"x"
    store.write([], 3)
    # Validate the entire packed batch before checking the writer clock.
    with pytest.raises(ValueError, match="invalid"):
        memory.advance_encoded(array("q", [1, -1, 2, -1]), b"xy")
    with pytest.raises(ValueError, match="clock changed"):
        memory.advance_encoded(array("q", [1, -1]), b"y")
    assert memory.step == 2 and store.read("page", 2) == []


def test_working_replay_requires_an_indexed_snapshot(journal_path: tuple[Path, Store]) -> None:
    _, store = journal_path
    memory = WorkingMemory({"a": None}, store=store, codecs={"a": Codec(encode_bytes, bytes)})
    rows, payload = array("q", [-1] * 3), bytearray(b"!")
    with pytest.raises(ValueError, match="indexed working memory"):
        memory.read_and_replay_into(array("q", [0, 0]), rows, payload, [1], resident_entries=1)
    assert rows.tolist() == [-1] * 3 and payload == b"!"


def test_working_reads_match_at_for_pins_retention_and_pending_writes(journal_path: tuple[Path, Store]) -> None:
    path, store = journal_path
    store.write([("a", 0, b"pin", None), ("a", 1, b"expired", None), ("a", 4, b"live", None),
                 ("a", 7, b"future", None), ("b", -2, b"early", None), ("b", 4, b"", None)], 5)
    store.pin("a", 0, True)
    memory = WorkingMemory({"a": 2, "local": 5, "b": None}, store=store,
                           codecs=dict.fromkeys(("b", "a"), Codec(encode_bytes, bytes)), resident_bytes=16)
    memory.write("a", b"pending")
    memory.write("b", b"")
    requests = [(0, 1), (0, 0), (1, -2), (0, 4), (1, 4), (0, 5), (0, 7), (1, 5), (0, 5), (0, 4)]
    points = array("q", (cell for pair in requests for cell in pair))
    rows = array("q", [-1]) * (3 * len(requests))
    payload = bytearray(64)
    initial = snapshot(path)
    result = memory.read_encoded_into(points, rows, payload, resident_entries=4)
    assert result["clock"] == 5 and result["hits"] == 4 and result["fetches"] == 6
    assert snapshot(path) == initial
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


def test_working_reads_reject_stale_clock_and_keep_outputs_atomic(journal_path: tuple[Path, Store]) -> None:
    _, store = journal_path
    store.write([("a", 0, b"old", None)], 1)
    memory = WorkingMemory({"a": None}, store=store, codecs={"a": Codec(encode_bytes, bytes)}, resident_bytes=0)
    memory.write("a", b"new")
    rows, payload = array("q", [-1]) * 6, bytearray(b"!" * 6)
    points = array("q", [0, 0, 0, 1])
    with pytest.raises(BufferError):
        memory.read_encoded_into(points, rows, memoryview(payload)[:5], resident_entries=0)
    assert rows == array("q", [-1]) * 6 and payload == b"!!!!!!"
    store.write([], 2)
    with pytest.raises(ValueError, match="clock changed"):
        memory.read_encoded_into(points, rows, payload, resident_entries=0)
    assert rows == array("q", [-1]) * 6 and payload == b"!!!!!!"
    assert memory.at("a", 1) == b"new"


@pytest.mark.parametrize(("resident_bytes", "expected_hits"), [(4, 0), (5, 1), (None, 1)])
def test_working_cache_shares_budget_and_checks_extreme_addresses(
        journal_path: tuple[Path, Store], resident_bytes: int | None, expected_hits: int) -> None:
    _, store = journal_path
    lowest, highest = -(2**63), 2**63 - 1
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
        journal_path: tuple[Path, Store], slots: int, hits: int) -> None:
    _, store = journal_path
    store.write([("page", 0, b"", None)], 1)
    memory = WorkingMemory({"page": None}, store=store, codecs={"page": Codec(encode_bytes, bytes)},
                           resident_entries=slots)
    memory.write("page", b"")
    result = memory.read_encoded_into(array("q", [0, 0, 0, 0]), array("q", [0]) * 6, bytearray(1),
                                      resident_entries=8)
    assert result["hits"] == hits and result["fetches"] == 2 - hits
    assert memory.paging.resident_entries == 1


def test_packed_native_frames_match_journal(journal_path: tuple[Path, Store], tmp_path: Path) -> None:
    from nca.memory import IndexedStore, StoreConflict

    if native.load("indexed_pages") is None:
        pytest.skip("native indexed storage unavailable")
    path, reference = journal_path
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
    assert receipt["clock"] == PageJournal(path).write_encoded(names, frames, groups, pages, payload) == 3
    for name in names:
        result = store.read_channel(name)
        assert (result["used"], result["capacity"]) == reference.usage()
        assert [(row["address"], row["bytes"]) for row in result["rows"]] == reference.read(name, 0, 3)
        for key in (b"", b"k"):
            rows = store.read_channel(name, key=key)["rows"]
            assert (rows[0]["address"] if rows else None) == reference.newest(name, key)


def test_indexed_steps_match_journal(journal_path: tuple[Path, Store], tmp_path: Path) -> None:
    from nca.memory import IndexedStore, StoreConflict

    if native.load("indexed_pages") is None:
        pytest.skip("native indexed storage unavailable")
    path, reference = journal_path
    journal = PageJournal(path)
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
        assert receipt["clock"] == journal.advance_encoded(start, names, limits, sizes, b"abkc") == start + 2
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


def test_repeated_working_reads_recheck_store_and_backend(
        journal_path: tuple[Path, Store], monkeypatch: pytest.MonkeyPatch) -> None:
    path, _ = journal_path
    store = Store(path.with_name("pages #1%.sqlite"), capacity_bytes=16)
    memory = WorkingMemory({"a": None}, store=store, codecs={"a": Codec(encode_bytes, bytes)}, resident_bytes=0)
    store.write([("a", 0, b"ok", None)], 0)
    rows, payload = array("q", [-1]) * 3, bytearray(2)

    def read() -> None:
        memory.read_encoded_into(array("q", [0, 0]), rows, payload, resident_entries=0)
        assert payload == b"ok"

    try:
        read()
        store._db.execute("BEGIN")
        with pytest.raises(sqlite3.ProgrammingError, match="transaction"):
            read()
        store._db.rollback()
        with monkeypatch.context() as context:
            context.setenv("NCA_NATIVE", "0")
            with pytest.raises(ImportError, match="native"):
                read()
        read()
    finally:
        store.close()
    with pytest.raises(sqlite3.ProgrammingError):
        read()
