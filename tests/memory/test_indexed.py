"""Native indexed store snapshot and admission semantics through the host API."""

import struct
import subprocess
import sys
from array import array
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Barrier

import pytest

from nca import native
from nca.memory import ChannelBatch, ChannelStep, IndexedStore, MemoryFull, PageChange, PageLookup, PageReceipt, StoreConflict, UncertainCommit
from storage_format import checksum, descriptor


@pytest.fixture
def store(tmp_path: Path) -> IndexedStore:
    if native.load("indexed_pages") is None:
        pytest.skip("build indexed_pages to exercise native storage")
    return IndexedStore(tmp_path / "store", directory_bytes=136)


def test_store_error_translation_covers_native_variants(store: IndexedStore) -> None:
    expected = {
        "Corrupt": ValueError, "Unsupported": ValueError, "Conflict": StoreConflict,
        "Storage": OSError, "Uncertain": UncertainCommit, "Exhausted": BufferError,
        "Capacity": MemoryFull, "RetainedParent": ValueError, "MissingParent": ValueError,
        "DigestMismatch": ValueError, "SupersessionType": ValueError, "Refused": ValueError, "Unreadable": ValueError,
        "EarlierFormat": ValueError, "NeedsCursor": ValueError,
    }
    assert set(store._kernel.RootError.variants) == set(expected)
    for variant, exception in expected.items():
        with pytest.raises(exception) as failure:
            store._raise(variant)
        assert type(failure.value) is exception


def test_atomic_changes_and_exact_reads(store: IndexedStore) -> None:
    pages: list[PageChange] = [dict(channel=7, address=i, bytes=b"x" * i) for i in range(3)]
    first = store.create(42, 1, pages, clock=10)
    ends = array("q", [99] * 5)
    data = bytearray(b"!" * 7)
    points: list[PageLookup] = [dict(channel=7, address=i) for i in (2, 3, 0, 2, 1)]
    assert store.read_into(points, ends, data) == first
    assert ends.tolist() == [2, -1, 2, 4, 5]
    assert data == b"xxxxx!!"
    with pytest.raises(BufferError):
        store.update(first, 2, [dict(channel=8, address=0, bytes=b"extra")])
    with pytest.raises(StoreConflict):
        store.update(first, 2, pages[::-1])
    with pytest.raises(StoreConflict):
        store.update(first, 2, pages, clock=9)
    assert store.inspect() == first
    second = store.update(first, 2, [dict(channel=7, address=1, bytes=b"new", expire_before=True)])
    assert second["entries"] == 2
    with pytest.raises(StoreConflict):
        store.update(first, 3, [])
    assert store.read_into(points, ends, data) == second
    assert ends.tolist() == [2, -1, -1, 4, 7]
    assert data == b"xxxxnew"


def test_retry_after_reopen_with_unpublished_tail(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    initial = store.create(42, 1, [dict(channel=1, address=0, bytes=b"old")])
    changes: list[PageChange] = [dict(channel=1, address=1, bytes=b"new", expire_before=True)]
    rows = array("Q", [1, 1, 3, 1])
    committed = store.update(initial, 2, changes, clock=7)
    with path.open("ab") as stream:
        stream.write(b"unpublished")
    before = path.read_bytes()
    reopened = IndexedStore(path)
    assert reopened.update_encoded(initial, 2, rows, b"new", clock=7) == committed
    assert reopened.update(initial, 2, changes, clock=7) == committed
    with pytest.raises(StoreConflict):
        reopened.update_encoded(initial, 2, rows, b"bad", clock=7)
    with pytest.raises(StoreConflict):
        reopened.update(initial, 2, changes, clock=8)
    foreign = initial.copy()
    foreign["store"] = 41
    with pytest.raises(StoreConflict):
        reopened.update(foreign, 2, changes, clock=7)
    assert path.read_bytes() == before
    latest = reopened.update(committed, 3, [], clock=8)
    after = path.read_bytes()
    assert IndexedStore(path).update_encoded(committed, 3, array("Q"), b"", clock=8) == latest
    with pytest.raises(StoreConflict):
        reopened.update(initial, 2, changes, clock=7)
    assert path.read_bytes() == after


def test_retry_and_next_commit_use_distinct_append_positions(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    initial = store.create(42, 1, [])
    rows = array("Q", [1, 0, 3, 0])
    with path.open("ab") as stream:
        stream.write(b"orphan before publication")
    first_end = path.stat().st_size
    published = store.update_encoded(initial, 2, rows, b"one", clock=1)
    with path.open("ab") as stream:
        stream.write(b"orphan after publication")
    image = path.read_bytes()
    assert image[first_end:first_end + 3] == b"one"

    reopened = IndexedStore(path)
    assert reopened.update_encoded(initial, 2, rows, b"one", clock=1) == published
    assert path.read_bytes() == image
    latest = reopened.update_encoded(published, 3, rows, b"two", clock=2)
    assert path.read_bytes()[8192:len(image) + 3] == image[8192:] + b"two"
    assert IndexedStore(path).inspect() == latest


def test_retry_checks_predecessor_manifest(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    initial = store.create(42, 1, [])
    committed = store.update(initial, 2, [], clock=1)
    with path.open("r+b") as stream:
        stream.seek(8192)
        stream.write(b"!")
    before = path.read_bytes()
    assert store.inspect() == committed
    with pytest.raises(ValueError, match="damaged"):
        store.update(initial, 2, [], clock=1)
    assert path.read_bytes() == before


def test_read_failure_preserves_output(store: IndexedStore, tmp_path: Path) -> None:
    store.create(1, 2, [dict(channel=1, address=i, bytes=b"abc") for i in range(2)])
    points: list[PageLookup] = [dict(channel=1, address=i) for i in range(2)]
    pairs = array("Q", [1, 0, 1, 1])
    ends = array("q", [9, 9])
    data = bytearray(b"------")
    with pytest.raises(BufferError):
        store.read_into(points, ends, memoryview(data)[:5])
    assert data == b"------" and ends.tolist() == [9, 9]
    with pytest.raises(BufferError):
        store.read_encoded_into(pairs, ends, memoryview(data)[:5])
    assert data == b"------" and ends.tolist() == [9, 9]
    with (tmp_path / "store").open("r+b") as stream:
        stream.seek(8195)
        stream.write(b"!")
    with pytest.raises(ValueError, match="damaged"):
        store.read_into(points, ends, data)
    assert data == b"------" and ends.tolist() == [9, 9]
    with pytest.raises(ValueError, match="damaged"):
        store.read_encoded_into(pairs, ends, data)
    assert data == b"------" and ends.tolist() == [9, 9]


def test_native_required(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setenv("NCA_NATIVE", "0")
    with pytest.raises(ImportError, match="indexed_pages"):
        IndexedStore(tmp_path / "absent")


def test_packed_points(store: IndexedStore) -> None:
    first = store.create(1, 1, [dict(channel=1, address=0, bytes=b"abc")])
    ends = array("q", [0, 0, 0, 7])
    data = bytearray(b"-------")
    assert store.read_encoded_into(array("Q", [1, 0, 1, 1, 1, 0]), ends, data) == first
    assert ends.tolist() == [3, -1, 6, 7] and data == b"abcabc-"
    with pytest.raises(StoreConflict):
        store.read_encoded_into(array("Q", [1]), ends, data)
    assert ends.tolist() == [3, -1, 6, 7] and data == b"abcabc-"


def test_packed_creation_is_exclusive_and_budgeted(tmp_path: Path, store: IndexedStore) -> None:
    rows = array("Q", [1, 0, 0, 0, 1, 1, 1, 0, 1, 2, 2, 0, 1, 3, 3, 0])
    with pytest.raises(BufferError):
        store.create_encoded(1, 1, rows, b"abc")
    assert not (tmp_path / "store").exists()
    first = store.create_encoded(1, 1, memoryview(rows)[:12], memoryview(b"ab"))
    with pytest.raises(OSError):
        store.create_encoded(2, 2, array("Q"), b"")
    assert store.inspect() == first


def test_bound_changes_own_bytes_and_preserve_retry_semantics(tmp_path: Path, store: IndexedStore) -> None:
    reference = IndexedStore(tmp_path / "reference")
    initial: list[PageChange] = [dict(channel=1, address=0, bytes=b"old")]
    first = store.create(1, 1, initial, clock=3)
    assert reference.create(1, 1, initial, clock=3) == first
    changes: list[PageChange] = [dict(channel=1, address=1, bytes=b"", expire_before=True),
                                 dict(channel=1, address=2, bytes=b"one\0two")]
    frozen = [change.copy() for change in changes]
    commit = store.bind_update(changes)
    changes[0]["expire_before"] = False
    changes[1]["bytes"] = b"changed"
    changes.clear()
    second = commit(first, 2, 4)
    assert commit(first, 2, 4) == second == reference.update(first, 2, frozen, clock=4)
    with pytest.raises(StoreConflict):
        commit(first, 3, 5)
    assert commit(second, 3, 5) == reference.update(second, 3, frozen, clock=5)
    assert (tmp_path / "store").read_bytes() == (tmp_path / "reference").read_bytes()


def test_bound_changes_validate_before_publication(store: IndexedStore) -> None:
    first = store.create(1, 1, [])
    page: PageChange = dict(channel=0, address=1, bytes=b"a")
    with pytest.raises(StoreConflict):
        store.bind_update([page, page])
    with pytest.raises(StoreConflict):
        store.bind_update([page, dict(channel=0, address=2, bytes=b"b", expire_before=True)])
    with pytest.raises(BufferError):
        store.bind_update([page] * 4)
    assert store.inspect() == first
    assert store.bind_update([])(first, 2, 1)["entries"] == 0


def test_packed_commits_match_structured(tmp_path: Path, store: IndexedStore) -> None:
    reference = IndexedStore(tmp_path / "reference")
    initial: list[PageChange] = [dict(channel=1, address=0, bytes=b"old"),
                                 dict(channel=2, address=2, bytes=b"keep")]
    first = store.create_encoded(1, 1, array("Q", [1, 0, 3, 0, 2, 2, 7, 0]), b"oldkeep", clock=3)
    assert reference.create(1, 1, initial, clock=3) == first
    assert (tmp_path / "store").read_bytes() == (tmp_path / "reference").read_bytes()
    changes: list[PageChange] = [dict(channel=1, address=1, bytes=b"", expire_before=True),
                                 dict(channel=1, address=2, bytes=b"one\0two")]
    rows = array("Q", [1, 1, 0, 1, 1, 2, 7, 0])
    second = store.update_encoded(first, 2, rows, b"one\0two", clock=4)
    assert reference.update(first, 2, changes, clock=4) == second
    assert (tmp_path / "store").read_bytes() == (tmp_path / "reference").read_bytes()
    with pytest.raises(StoreConflict):
        store.update_encoded(first, 3, rows, b"one\0two")
    with pytest.raises(BufferError):
        store.update_encoded(second, 3, array("Q", [3, 0, 0, 0]), b"")
    assert store.inspect() == second
    assert store.update_encoded(second, 3, array("Q"), b"", clock=5) == reference.update(second, 3, [], clock=5)
    assert (tmp_path / "store").read_bytes() == (tmp_path / "reference").read_bytes()


@pytest.mark.parametrize("metadata", [
    [1, 0, 1], [1, 0, 1, 2], [1, 0, 2**64 - 1, 0], [1, 0, 0, 0],
    [1, 0, 1, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0],
    [1, 0, 0, 0, 1, 1, 1, 1], [2, 0, 0, 0, 1, 0, 1, 0],
])
def test_malformed_packed_writes_leave_store_unchanged(
        tmp_path: Path, store: IndexedStore, metadata: list[int]) -> None:
    with pytest.raises(StoreConflict):
        store.create_encoded(1, 1, array("Q", metadata), b"x")
    assert not (tmp_path / "store").exists()
    first = store.create_encoded(1, 1, array("Q"), b"")
    before = (tmp_path / "store").read_bytes()
    with pytest.raises(StoreConflict):
        store.update_encoded(first, 2, array("Q", metadata), b"x")
    assert (tmp_path / "store").read_bytes() == before


def test_descriptor_window_crosses_a_shared_run_boundary(tmp_path: Path) -> None:
    if native.load("indexed_pages") is None:
        pytest.skip("build indexed_pages for directory checks")
    path = tmp_path / "runs"
    store = IndexedStore(path)
    # All 256 single-byte CRCs come from independent polynomial division.
    # Descriptor 170 straddles the 4096-byte read window.
    payload = bytes(range(256))
    start = 8192 + len(payload)
    leaves = [struct.pack("<5Q", 1, i, 8192 + i, 1, checksum(bytes([i]))) for i in payload]
    manifest = b"NCAPAGE\x03" + bytes(8) + b"".join(
        struct.pack("<3Q", 1, start + 40 * i, checksum(leaf)) for i, leaf in enumerate(leaves))
    root = descriptor(0, start + 40 * len(leaves), manifest).ljust(8192, b"\0")
    image = root + payload + b"".join(leaves) + manifest
    path.write_bytes(image)
    points: list[PageLookup] = [dict(channel=1, address=i) for i in payload]
    output = bytearray(256)
    ends = array("q", [0]) * 256
    receipt = store.read_into(points, ends, output)
    assert output == payload and ends.tolist() == list(range(1, 257))
    assert store.compact_to(tmp_path / "copy", receipt) == receipt
    updated = store.update(receipt, 12, [dict(channel=1, address=170, bytes=b"!")])
    assert store.read_into(points, ends, output) == updated
    assert output == payload[:170] + b"!" + payload[171:]
    # An intact manifest cannot hide damage to a referenced leaf after refill.
    damaged = bytearray(image)
    damaged[start + 170 * 40 + 32] ^= 1
    path.write_bytes(damaged)
    with pytest.raises(ValueError, match="damaged"):
        store.inspect()


def test_shared_directory_blocks(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    large = IndexedStore(path)
    pages: list[PageChange] = [dict(channel=1, address=i, bytes=bytes([i])) for i in range(250)]
    snapshot = large.create(42, 1, pages)
    original = path.stat().st_size
    expected = bytearray(range(250))
    for transaction, address in enumerate((125, 225), 2):
        snapshot = large.update(snapshot, transaction, [dict(channel=1, address=address, bytes=b"!")])
        expected[address] = 33
    # Two manifests, each with three references and one changed leaf.
    assert path.stat().st_size - original == 2 * (1 + 16 + 3 * 24) + 150 * 40
    reopened = IndexedStore(path)
    output = bytearray(250)
    points: list[PageLookup] = [dict(channel=1, address=i) for i in range(250)]
    assert reopened.read_into(points, array("q", [0]) * 250, output) == snapshot
    assert output == expected
    with pytest.raises(BufferError):
        IndexedStore(path, directory_bytes=3000).inspect()
    # The small manifest still references all 250 decoded entries.
    required = 16 + 250 * 40
    short = IndexedStore(path, directory_bytes=required - 1)
    destination = tmp_path / "copy"
    with pytest.raises(BufferError):
        short.inspect()
    with pytest.raises(BufferError):
        short.compact_to(destination, snapshot)
    assert not destination.exists()
    exact = IndexedStore(path, directory_bytes=required)
    assert exact.inspect() == snapshot
    assert exact.compact_to(destination, snapshot) == snapshot
    assert IndexedStore(destination).inspect() == snapshot
    # The first leaf belongs to the initial flat manifest, now outside both roots.
    with path.open("r+b") as stream:
        stream.seek(original - 250 * 40 + 32)
        stream.write(b"!")
    with pytest.raises(ValueError, match="damaged"):
        reopened.inspect()
    # A match in the last leaf still requires validation of the first.
    damaged = path.read_bytes()
    ends = array("q", [-1])
    target = bytearray(b"?")
    with pytest.raises(ValueError, match="damaged"):
        reopened.read_encoded_into(array("Q", [1, 249]), ends, target)
    assert ends.tolist() == [-1] and target == b"?"
    assert path.read_bytes() == damaged


@pytest.mark.parametrize("count,offset", [(0, 0), (101, 0), (1, 0), (1, 64), (1, 8192), (1, 2**64 - 1)])
def test_invalid_directory_reference(store: IndexedStore, tmp_path: Path, count: int, offset: int) -> None:
    manifest = b"NCAPAGE\x02" + struct.pack("<4Q", 0, count, offset, 0)
    (tmp_path / "store").write_bytes(descriptor(0, 8192, manifest).ljust(8192, b"\0") + manifest)
    with pytest.raises(ValueError, match="damaged"):
        store.inspect()


def test_sparse_reads_keep_full_count_and_resolve_collisions(store: IndexedStore) -> None:
    # hash(0, 0) == hash(1, splitmix64_finalizer(1)).
    collision = 0x5692161D100B05E5
    snapshot = store.create(7, 1, [
        dict(channel=0, address=0, bytes=b"a"),
        dict(channel=1, address=collision, bytes=b"b"),
        dict(channel=2, address=0, bytes=b"c"),
    ])
    pairs = array("Q", [1, collision, 0, 0, 1, collision, 3, 0])
    ends = array("q", [0]) * 4
    data = bytearray(3)
    assert store.read_encoded_into(pairs, ends, data) == snapshot
    assert ends.tolist() == [1, 2, 3, -1]
    assert data == b"bab"
    assert store.read_into([], array("q"), bytearray()) == snapshot
    assert store.inspect() == snapshot


def test_reads_and_expiry_check_order_across_blocks(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    writer = IndexedStore(path)
    snapshot = writer.create(42, 10, [])
    records = b"".join(struct.pack("<5Q", 0, min(i, 99), 8192, 0, 0) for i in range(101))
    manifest = b"NCAPAGE\x01" + bytes(8) + records
    damaged = descriptor(0, 8192, manifest).ljust(8192, b"\0") + manifest
    path.write_bytes(damaged)
    ends = array("q", [42])
    with pytest.raises(ValueError, match="damaged"):
        IndexedStore(path).read_into([dict(channel=0, address=1)], ends, bytearray())
    assert ends.tolist() == [42]
    with pytest.raises(ValueError, match="damaged"):
        writer.update(snapshot, 11, [dict(channel=0, address=101, bytes=b"new", expire_before=True)])
    assert path.read_bytes() == damaged


def test_streamed_checkpoints_match_ordered_map(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    writer = IndexedStore(path)
    live = {(channel, address): bytes([channel, address % 256])
            for channel in range(3) for address in range(0, 414, 2)}
    initial: list[PageChange] = [dict(channel=c, address=a, bytes=data) for (c, a), data in live.items()]
    snapshot = writer.create(42, 1, initial)
    # Exercise partial and full leaves, expiry across a channel boundary,
    # insertion before the next leaf, an empty transaction and a dense rewrite.
    batches = [
        [(0, 199, False), (1, 0, False), (2, 412, False)],
        [(0, 200, True), (0, 201, False), (1, 400, True), (3, 0, False)],
        [],
        [(0, 210, False), (1, 401, False), (2, 202, True)],
        [(c, a, a == 0) for c in range(4) for a in range(415)],
        [(0, 414, True), (1, 415, True), (2, 416, True), (3, 417, True)],
    ]
    for transaction, batch in enumerate(batches, 2):
        rows = array("Q")
        payload = bytearray()
        changes: list[PageChange] = []
        for channel, address, expire in batch:
            if expire:
                live = {key: value for key, value in live.items() if key[0] != channel or key[1] >= address}
            data = bytes([transaction]) * (address % 5)
            live[channel, address] = data
            changes.append(dict(channel=channel, address=address, bytes=data, expire_before=expire))
            payload.extend(data)
            rows.extend((channel, address, len(payload), int(expire)))
        if transaction % 2:
            snapshot = writer.update_encoded(snapshot, transaction, rows, bytes(payload))
        else:
            snapshot = writer.update(snapshot, transaction, changes)
        assert snapshot["entries"] == len(live)
        keys = sorted(live)
        points = array("Q", (n for key in keys for n in key))
        ends = array("q", [0]) * len(keys)
        expected = b"".join(live[key] for key in keys)
        output = bytearray(len(expected))
        assert IndexedStore(path).read_encoded_into(points, ends, output) == snapshot
        assert output == expected
        assert [output[left:right] for left, right in zip([0, *ends[:-1]], ends, strict=True)] == [live[k] for k in keys]


def test_checkpoint_budget_failure_after_shared_prefix(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    writer = IndexedStore(path, directory_bytes=16 + 200 * 40)
    pages: list[PageChange] = [dict(channel=1, address=i, bytes=b"x") for i in range(200)]
    snapshot = writer.create(17, 1, pages)
    before = path.read_bytes()
    with pytest.raises(BufferError):
        writer.update(snapshot, 2, [dict(channel=2, address=0, bytes=b"overflow")])
    assert path.read_bytes() == before
    assert writer.inspect() == snapshot
    updated = writer.update(snapshot, 2, [dict(channel=1, address=199, bytes=b"ok")])
    assert updated["entries"] == 200 and updated["generation"] == 1


@pytest.mark.parametrize("count", [199, 200, 201])
def test_append_across_directory_boundary(store: IndexedStore, tmp_path: Path, count: int) -> None:
    writer = IndexedStore(tmp_path / "append")
    pages: list[PageChange] = [dict(channel=1, address=i, bytes=b"a") for i in range(count)]
    first = writer.create(21, 1, pages)
    updated = writer.update(first, 2, [dict(channel=1, address=count, bytes=b"b")])
    assert updated["entries"] == count + 1
    points: list[PageLookup] = [dict(channel=1, address=i) for i in (count - 1, count)]
    data = bytearray(2)
    assert writer.read_into(points, array("q", [0, 0]), data) == updated
    assert data == b"ab"


def test_flat_checkpoint_with_single_shared_tail_entry(store: IndexedStore, tmp_path: Path) -> None:
    # Three triples would cost more than the one unchanged entry saves.
    path = tmp_path / "store"
    writer = IndexedStore(path, directory_bytes=16 + 201 * 40)
    pages: list[PageChange] = [dict(channel=0, address=i, bytes=b"a") for i in range(201)]
    snapshot = writer.create(21, 1, pages)
    changes: list[PageChange] = [dict(channel=0, address=i, bytes=b"b") for i in range(200)]
    updated = writer.update(snapshot, 2, changes)
    assert path.read_bytes()[-(16 + 201 * 40):][:8] == b"NCAPAGE\x01"
    data = bytearray(201)
    points: list[PageLookup] = [dict(channel=0, address=i) for i in range(201)]
    assert writer.read_into(points, array("q", [0]) * 201, data) == updated
    assert data == b"b" * 200 + b"a"


def test_compact_live_generation(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    source = IndexedStore(path)
    pages: list[PageChange] = [dict(channel=1, address=i, bytes=bytes([i])) for i in range(201)]
    pages.append(dict(channel=2, address=0, bytes=b"expired" * 20000))
    first = source.create(42, 10, pages)
    large = bytes(range(256)) * 513
    current = source.update(first, 11, [
        dict(channel=1, address=200, bytes=large),
        dict(channel=2, address=1, bytes=b"", expire_before=True),
    ], clock=0x0102030405060708)
    with path.open("ab") as stream:
        stream.write(b"unpublished")
    original = path.read_bytes()
    target = tmp_path / "compact"
    size = 8192 + 200 + len(large) + 16 + 202 * 40
    with pytest.raises(StoreConflict):
        source.compact_to(target, first)
    with pytest.raises(BufferError):
        source.compact_to(target, current, output_bytes=size - 1)
    assert not target.exists()
    assert source.compact_to(target, current, output_bytes=size) == current
    image = target.read_bytes()
    assert len(image) == size < len(original)
    assert target.stat().st_mode & 0o077 == 0
    assert image[8192:8192 + 200 + len(large)] == bytes(range(200)) + large
    manifest = image[8192 + 200 + len(large):]
    assert image[:4096] == bytes(4096)
    assert image[4096:4160] == descriptor(1, 8192 + 200 + len(large), manifest)
    assert manifest[:16] == b"NCAPAGE\x01" + bytes(range(8, 0, -1))
    with pytest.raises(OSError):
        source.compact_to(target, current)
    with pytest.raises(OSError):
        source.compact_to(path, current)
    assert target.read_bytes() == image
    compact = IndexedStore(target)
    points: list[PageLookup] = [dict(channel=1, address=i) for i in range(201)]
    points.extend([dict(channel=2, address=0), dict(channel=2, address=1)])
    output = bytearray(200 + len(large))
    ends = array("q", [0]) * len(points)
    assert compact.read_into(points, ends, output) == current
    assert output == bytes(range(200)) + large
    assert ends[-2:].tolist() == [-1, len(output)]
    assert compact.update(current, 12, [], clock=current["clock"] + 1)["generation"] == 2
    assert source.inspect() == current and path.read_bytes() == original


def test_compaction_never_publishes_corrupt_payload(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "store"
    current = store.create(9, 5, [dict(channel=0, address=0, bytes=b"x" * 65537)])
    with path.open("r+b") as stream:
        stream.seek(8192 + 65536)
        stream.write(b"!")
    original = path.read_bytes()
    target = tmp_path / "copy"
    with pytest.raises(ValueError, match="damaged"):
        store.compact_to(target, current)
    assert path.read_bytes() == original
    assert list(tmp_path.iterdir()) == [path]


def test_empty_compaction(store: IndexedStore, tmp_path: Path) -> None:
    current = store.create(42, 10, [])
    target = tmp_path / "empty"
    assert store.compact_to(target, current, output_bytes=8208) == current
    assert target.read_bytes() == (tmp_path / "store").read_bytes()


def test_compaction_write_failure(store: IndexedStore, tmp_path: Path) -> None:
    current = store.create(42, 1, [dict(channel=1, address=0, bytes=b"x" * 1024)])
    # Isolate the process-wide limit and force a short write after admission.
    subprocess.run([sys.executable, "-c", """
import resource
import signal
import sys
from pathlib import Path
from threading import Barrier
from nca.memory import IndexedStore

directory = Path(sys.argv[1])
source = IndexedStore(directory / "store")
receipt = source.inspect()
signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
resource.setrlimit(resource.RLIMIT_FSIZE, (8300, 8300))
try:
    source.compact_to(directory / "copy", receipt)
except OSError:
    pass
else:
    raise AssertionError("short write accepted")
""", str(tmp_path)], check=True)
    assert list(tmp_path.iterdir()) == [tmp_path / "store"]
    assert store.inspect() == current


def test_named_channel_admission(tmp_path: Path, store: IndexedStore) -> None:
    path = tmp_path / "named"
    named = IndexedStore(path)
    first = named.create_channels(7, 1, capacity_bytes=6)
    assert path.stat().st_mode & 0o077 == 0
    with pytest.raises(OSError):
        named.create_channels(8, 1, capacity_bytes=100)
    assert list(tmp_path.iterdir()) == [path]
    second = named.write_channel(first, 2, 10, "a", [
        dict(address=0, bytes=b"data", key=b"x", keyed=True),
        dict(address=3, bytes=b"", key=b""),
    ])
    before = path.read_bytes()
    with pytest.raises(MemoryFull):
        named.write_channel(second, 3, 11, "b", [
            dict(address=1, bytes=b"x", key=b""), dict(address=2, bytes=b"", key=b"k", keyed=True)
        ])
    for receipt, clock, address in ((first, 11, 1), (second, 9, 1), (second, 11, 3)):
        with pytest.raises(StoreConflict):
            named.write_channel(receipt, 3, clock, "a", [dict(address=address, bytes=b"", key=b"")])
    with pytest.raises(StoreConflict):
        named.write_channel(second, 3, 11, "a", [dict(address=i, bytes=b"", key=b"") for i in (2, 1)])
    with pytest.raises(BufferError):
        IndexedStore(path, directory_bytes=256).write_channel(
            second, 3, 11, "b", [dict(address=1, bytes=b"x", key=b"")])
    assert path.read_bytes() == before
    third = named.write_channel(second, 3, 11, "b", [dict(address=1, bytes=b"x", key=b"")])
    assert named.read_channel("a")["used"] == 6
    assert named.read_channel("b")["receipt"] == third
    assert named.read_channel("b", key=b"")["rows"] == []


def test_named_writers_share_capacity(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "race"
    first = IndexedStore(path).create_channels(1, 1, capacity_bytes=1)
    barrier = Barrier(2)

    def write(transaction: int) -> int:
        client = IndexedStore(path)
        barrier.wait(timeout=5)
        try:
            client.write_channel(first, transaction, 1, str(transaction),
                                 [dict(address=1, bytes=b"x", key=b"")])
        except StoreConflict:
            return 0
        return transaction

    with ThreadPoolExecutor(max_workers=2) as pool:
        winners = [value for value in pool.map(write, (2, 3)) if value]
    assert len(winners) == 1
    current = IndexedStore(path)
    assert current.inspect()["transaction"] == winners[0]
    assert current.read_channel(str(winners[0]))["used"] == 1
    assert current.read_channel(str(5 - winners[0]))["rows"] == []


def test_named_write_rejects_underreported_usage(tmp_path: Path, store: IndexedStore) -> None:
    named = IndexedStore(tmp_path / "named")
    first = named.create_channels(7, 1, capacity_bytes=1)
    second = named.write_channel(first, 2, 0, "a", [dict(address=1, bytes=b"x", key=b"")])
    header = bytearray(72)
    named.read_into([dict(channel=0, address=0)], array("q", [0]), header)
    struct.pack_into("<Q", header, 16, 0)
    damaged = named.update(second, 3, [dict(channel=0, address=0, bytes=bytes(header))])
    with pytest.raises(ValueError, match="damaged"):
        named.write_channel(damaged, 4, 1, "b", [dict(address=2, bytes=b"y", key=b"")])
    assert named.inspect() == damaged


def test_expire_and_insert_at_capacity(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "limited"
    named = IndexedStore(path, directory_bytes=256)
    first = named.create_channels(1, 1, capacity_bytes=6)
    second = named.write_channel(first, 2, 1, "a", [
        dict(address=0, bytes=b"x", keyed=True, key=b"k"),
        dict(address=1, bytes=b"data", key=b""),
    ])
    pinned = named.pin_channel(second, 3, "a", 0, True)
    assert named.forget_channel(pinned, 4, "a", 1) == pinned
    before = path.read_bytes()
    with pytest.raises(MemoryFull):
        named.write_channel(pinned, 4, 2, "a", [dict(address=2, bytes=b"extra", key=b"")], before=2)
    with pytest.raises(StoreConflict):
        named.forget_channel(second, 4, "a", 2)
    assert path.read_bytes() == before
    advanced = named.write_channel(pinned, 4, 2, "a", [dict(address=2, bytes=b"next", key=b"")], before=2)
    assert advanced["generation"] == pinned["generation"] + 1
    assert named.read_channel("a")["rows"] == [
        dict(address=0, bytes=b"x", pinned=True), dict(address=2, bytes=b"next", pinned=False),
    ]
    expired = named.forget_channel(advanced, 5, "a", 3)
    assert named.read_channel("a")["used"] == 2
    empty = named.pin_channel(expired, 6, "a", 0, False, before=3)
    assert empty["entries"] == 2 and named.read_channel("a")["used"] == 0
    assert named.forget_channel(empty, 7, "missing", 0) == empty


def test_incoming_expired_pages_are_not_charged(store: IndexedStore, tmp_path: Path) -> None:
    named = IndexedStore(tmp_path / "expiry")
    first = named.create_channels(4, 1, capacity_bytes=1)
    current = named.write_channel(first, 2, 1, "a", [dict(address=0, bytes=b"a", key=b"")], before=-4)
    assert named.read_channel("a")["used"] == 1
    current = named.write_channel(current, 3, 2, "a", [
        dict(address=0, bytes=b"expired", key=b"old", keyed=True),
        dict(address=1, bytes=b"b", key=b""),
    ], before=1)
    assert named.read_channel("a")["rows"] == [dict(address=1, pinned=False, bytes=b"b")]
    assert named.read_channel("a", key=b"old")["rows"] == []
    current = named.write_channel(current, 4, 3, "a", [
        dict(address=2, bytes=b"expired", key=b""),
    ], before=3)
    assert current["clock"] == 3 and named.read_channel("a")["used"] == 0


@pytest.mark.parametrize("reverse", [True, False])
def test_atomic_frame_reuses_other_channels_capacity(
    store: IndexedStore, tmp_path: Path, reverse: bool,
) -> None:
    path = tmp_path / "frame"
    client = IndexedStore(path, directory_bytes=296)
    initial = client.create_channels(5, 1, capacity_bytes=6)
    full = client.write_frame(initial, 2, 1, [
        dict(name=name, writes=[dict(address=1, bytes=b"ab", key=b"k", keyed=True)])
        for name in (b"a", b"b")
    ])
    assert full["generation"] == 1 and full["entries"] == 7
    frame: list[ChannelBatch] = [
        dict(name=b"b", writes=[dict(address=2, bytes=b"xyz", key=b"")]),
        dict(name=b"a", writes=[], before=2),
    ]
    next_frame = client.write_frame(full, 3, 2, frame[::-1] if reverse else frame)
    reopened = IndexedStore(path)
    assert reopened.inspect() == next_frame
    assert next_frame["generation"] == 2 and next_frame["entries"] == 7
    assert reopened.read_channel("a")["rows"] == []
    assert reopened.read_channel("b")["used"] == 6
    assert [row["bytes"] for row in reopened.read_channel("b")["rows"]] == [b"ab", b"xyz"]
    clock_only = reopened.write_frame(next_frame, 4, 3, [])
    assert clock_only["clock"] == 3 and clock_only["entries"] == 7
    with pytest.raises(StoreConflict):
        client.write_frame(full, 5, 4, frame)


def test_frame_rolls_back_every_channel(store: IndexedStore, tmp_path: Path) -> None:
    path = tmp_path / "frame"
    client = IndexedStore(path)
    first = client.create_channels(6, 1, capacity_bytes=8)
    receipt = client.write_channel(first, 2, 1, "a", [dict(address=1, bytes=b"old", key=b"")])
    before = path.read_bytes()
    changes: list[ChannelBatch] = [
        dict(name=b"a", writes=[], before=2),
        dict(name=b"b", writes=[dict(address=1, bytes=b"new", key=b"")]),
    ]
    with pytest.raises(MemoryFull):
        client.write_frame(receipt, 3, 2, [
            *changes, dict(name=b"c", writes=[dict(address=1, bytes=b"excess", key=b"")]),
        ])
    with pytest.raises(StoreConflict):
        client.write_frame(receipt, 3, 2, [*changes, changes[0]])
    with pytest.raises(StoreConflict):
        client.write_frame(receipt, 3, 2, [
            *changes, dict(name=b"c", writes=[dict(address=1, bytes=b"", key=b"")] * 2),
        ])
    assert path.read_bytes() == before
    assert client.inspect() == receipt
    current = client.write_frame(receipt, 3, 2, [
        dict(name=b"a", writes=[], change_pin=True, address=1, pinned=True, before=2),
        changes[1],
    ])
    assert current["generation"] == receipt["generation"] + 1
    assert client.read_channel("a")["rows"] == [dict(address=1, bytes=b"old", pinned=True)]
    assert client.read_channel("b")["used"] == 6


@pytest.mark.usefixtures("store")
def test_expiry_preserves_short_pinned_key_after_long_key(tmp_path: Path) -> None:
    store = IndexedStore(tmp_path / "keys")
    initial = store.create_channels(1, 1, capacity_bytes=256)
    steps: list[ChannelStep] = [
        dict(clock=1, batches=[dict(name=b"a", writes=[
            dict(address=1, bytes=b"first", key=b"long" * 32, keyed=True),
            dict(address=2, bytes=b"second", key=b"x", keyed=True)])]),
        dict(clock=2, batches=[dict(name=b"a", writes=[], change_pin=True, address=2, pinned=True, before=3)]),
    ]
    store.write_frames(initial, 2, steps)
    expected = [dict(address=2, bytes=b"second", pinned=True)]
    assert store.read_channel("a", key=b"x")["rows"] == expected
    assert store.read_channel("a")["used"] == 7
    assert store.read_channel("a", key=b"long" * 32)["rows"] == []


@pytest.mark.usefixtures("store")
def test_private_steps_share_pins_expiry_and_capacity(tmp_path: Path) -> None:
    path = tmp_path / "store"
    store = IndexedStore(path, directory_bytes=296)
    initial = store.create_channels(12, 1, capacity_bytes=20)
    steps: list[ChannelStep] = [
        dict(clock=1, batches=[dict(name=b"a", writes=[
            dict(address=1, bytes=b"temporary-only", key=b"key", keyed=True)])]),
        dict(clock=2, batches=[dict(name=b"a", writes=[], change_pin=True, address=1, pinned=True, before=2)]),
        dict(clock=3, batches=[dict(name=b"a", writes=[], before=3)]),
    ]
    # A page pinned in step two still consumes capacity in step four.
    too_large: ChannelStep = dict(clock=4, batches=[dict(
        name=b"b", writes=[dict(address=4, bytes=b"data", key=b"")])])
    before = path.read_bytes()
    with pytest.raises(MemoryFull):
        store.write_frames(initial, 2, [*steps, too_large])
    assert path.read_bytes() == before
    release: ChannelBatch = dict(name=b"a", writes=[], change_pin=True, address=1, pinned=False, before=4)
    steps.append(dict(clock=4, batches=[*too_large["batches"], release]))
    steps.append(dict(clock=4, batches=[dict(name=b"a", writes=[
        dict(address=1, bytes=b"new", key=b"", keyed=True)])]))
    steps.append(dict(clock=5, batches=[]))
    committed = store.write_frames(initial, 2, steps)
    assert committed == dict(initial, generation=1, transaction=2, clock=5, entries=7)
    assert b"temporary-only" not in path.read_bytes()
    reopened = IndexedStore(path)
    assert reopened.read_channel("a", key=b"")["rows"] == [dict(address=1, bytes=b"new", pinned=False)]
    assert reopened.read_channel("b")["used"] == 7
    assert reopened.read_channel("b")["rows"] == [dict(address=4, bytes=b"data", pinned=False)]
    with pytest.raises(StoreConflict):
        store.write_frames(initial, 3, steps)


@pytest.mark.usefixtures("store")
def test_private_directory_reuse_preserves_the_published_snapshot(tmp_path: Path) -> None:
    path = tmp_path / "store"
    store = IndexedStore(path)
    initial = store.create_channels(1, 1, capacity_bytes=256)
    seed: ChannelStep = dict(clock=1, batches=[
        dict(name=name, writes=[dict(address=0, bytes=b"original", key=b"")])
        for name in (b"left", b"middle", b"right")])
    published = store.write_frames(initial, 2, [seed])
    before = path.read_bytes()
    steps: list[ChannelStep] = [
        dict(clock=i + 1, batches=[
            dict(name=name, before=max(0, i - 2), writes=[dict(address=i, bytes=bytes([i]), key=b"")])
            for name in (b"left", b"right")])
        for i in range(1, 65)]
    rewind: ChannelStep = dict(clock=1, batches=[])
    with pytest.raises(StoreConflict):
        store.write_frames(published, 3, [*steps, rewind])
    assert path.read_bytes() == before
    committed = store.write_frames(published, 3, steps)
    reopened = IndexedStore(path)
    assert reopened.inspect() == committed
    assert reopened.read_channel("middle")["rows"] == [dict(address=0, bytes=b"original", pinned=False)]
    for name in ("left", "right"):
        assert reopened.read_channel(name)["rows"] == [
            dict(address=i, bytes=bytes([i]), pinned=False) for i in range(62, 65)]


@pytest.mark.usefixtures("store")
def test_step_admission_is_atomic(tmp_path: Path) -> None:
    path = tmp_path / "store"
    store = IndexedStore(path, directory_bytes=176)
    initial = store.create_channels(1, 1, capacity_bytes=5)
    step: ChannelStep = dict(clock=1, batches=[dict(name=b"a", writes=[
        dict(address=1, bytes=b"data", key=b"k", keyed=True)])])
    later: ChannelStep = dict(clock=2, batches=[])
    before = path.read_bytes()
    rewind: ChannelStep = dict(clock=0, batches=[])
    for last in (step, rewind):
        with pytest.raises(StoreConflict):
            store.write_frames(initial, 2, [step, last])
    # 72-byte header, 26-byte channel, 4 data bytes and 2 metadata bytes,
    # followed by a clock-only header.
    with pytest.raises(BufferError):
        store.write_frames(initial, 2, [step, later], staging_bytes=175)
    assert path.read_bytes() == before
    assert store.write_frames(initial, 2, [], staging_bytes=0) == initial
    result = store.write_frames(initial, 2, [step, later], staging_bytes=176)
    assert result["clock"] == 2 and result["generation"] == 1


@pytest.mark.usefixtures("store")
def test_working_points_are_atomic_and_snapshot_scoped(tmp_path: Path) -> None:
    from nca.memory import CachedPageReadResult, ChannelState

    client = IndexedStore(tmp_path / "points")
    initial = client.create_channels(1, 1, capacity_bytes=256)
    previous = client.write_channel(initial, 2, 4, "a", [
        dict(address=i, bytes=value, key=b"") for i, value in enumerate((b"a", b"b", b"", b"d", b"old"))])
    receipt = client.pin_channel(previous, 3, "a", 0, True)
    states: list[ChannelState] = [dict(retention=3, pending=True, encoded=b"new")]
    points = array("q", [0, 0, 0, 1, 0, 2, 0, 3, 0, 3, 0, 4, 0, -1])
    rows = array("q", [-1]) * 15
    payload = bytearray(b"!!!!!!")

    def read(snapshot: PageReceipt, capacity: int = 6) -> CachedPageReadResult:
        return client.read_working_into(snapshot, ["a"], states, points, rows, memoryview(payload)[:capacity],
                                        resident_bytes=4, resident_entries=2)

    with pytest.raises(StoreConflict):
        read(previous)
    with pytest.raises(BufferError):
        read(receipt, 5)
    points[-2] = 1
    with pytest.raises(StoreConflict):
        read(receipt)
    assert rows.tolist() == [-1] * 15 and payload == b"!!!!!!"
    points[-2] = 0
    assert read(receipt) == dict(clock=4, rows=5, bytes=6, hits=2, fetches=5)
    assert rows.tolist() == [0, 0, 1, 2, 2, 1, 3, 3, 2, 4, 3, 3, 5, 4, 6]
    assert payload == b"addnew"


@pytest.mark.usefixtures("store")
def test_replay_uses_only_staged_rows_from_the_requested_snapshot(tmp_path: Path) -> None:
    from nca.memory import ChannelState, replay_reads

    client = IndexedStore(tmp_path / "snapshot")
    initial = client.create_channels(1, 1, capacity_bytes=256)
    receipt = client.write_channel(initial, 2, 4, "a", [
        dict(address=2, bytes=b"", key=b""), dict(address=3, bytes=b"abc", key=b"")])
    states: list[ChannelState] = [dict(retention=3, pending=True, encoded=b"p")]
    points = array("q", [0, 2, 0, 1, 0, 3, 0, 3, 0, 4, 0, 4])
    rows = array("q", [-1]) * 18
    payload = bytearray(b"!" * 9)
    budgets = [4, 0, 4, 1]
    with pytest.raises(StoreConflict):
        client.read_and_replay_into(initial, ["a"], states, points, rows, payload, budgets,
                                    resident_bytes=4, resident_entries=2)
    with pytest.raises(BufferError):
        client.read_and_replay_into(receipt, ["a"], states, points, rows, memoryview(payload)[:7], budgets,
                                    resident_bytes=4, resident_entries=2)
    # Unsorted native budgets fail after staging the read, before any output copy.
    kernel = client._kernel
    misses = array("q", [-1, -1])
    with pytest.raises(kernel.RootError):
        kernel.read_and_replay_into(client._path, receipt, states, ["a"], points, rows, payload,
                                    dict(bytes=4, entries=2), client._budget, array("q", [4, 0]), misses, False)
    assert misses.tolist() == [-1, -1]
    assert rows.tolist() == [-1] * 18 and payload == b"!" * 9
    result, report = client.read_and_replay_into(receipt, ["a"], states, points, rows, payload, budgets,
                                                 resident_bytes=4, resident_entries=2)
    assert result == dict(clock=4, rows=5, bytes=8, hits=3, fetches=3)
    assert payload == b"abcabcpp!" and rows[15:].tolist() == [-1] * 3
    assert rows[:15].tolist() == [0, 2, 0, 2, 3, 3, 3, 3, 6, 4, 4, 7, 5, 4, 8]
    assert report.reads == 5 and report.misses == (3, 5, 3, 4)
    if native.load("residency") is not None:
        assert report == replay_reads(points, rows[:15], budgets, resident_entries=2)


def test_indexed_memory_without_sqlite_modules(store: IndexedStore, tmp_path: Path) -> None:
    store.create_channels(1, 1, capacity_bytes=4096)
    subprocess.run([sys.executable, "-c", """
import sys
sys.modules["sqlite3"] = sys.modules["_sqlite3"] = sys.modules["nca.native.old_stores"] = None

from nca.effects import expert_scope
from nca.memory import Codec, IndexedStore, MemoryRecord, MemoryStore, Store, WorkingMemory, record_store

def working(store):
    return WorkingMemory({"seen": 2}, store=store, codecs={"seen": Codec(str.encode, bytes.decode)},
                         resident_bytes=0)

store = IndexedStore(sys.argv[1])
memory = working(store)
memory.write("seen", "value")
memory.advance()
with expert_scope(frozenset({"read", "write"})):
    channel = store.records(read_effect="read", write_effect="write")
    original = MemoryRecord("item", b"body", "host", 1)
    reference = channel.append(original)
    channel.close()
    reopened = IndexedStore(sys.argv[1])
    assert working(reopened).at("seen", 0) == "value"
    records = record_store(sys.argv[1], capacity_bytes=4096, read_effect="read", write_effect="write")
    assert records.replay(limit=1) == ((1, reference, original),)
    assert records.get(reference) == original
    shared = Store(sys.argv[1], capacity_bytes=4096)
    assert working(shared).at("seen", 0) == "value"
    single = MemoryStore(sys.argv[1], capacity_bytes=4096, read_effect="read", write_effect="write")
    assert single.get(reference) == original
    single.close()
    shared.close()
""", str(tmp_path / "store")], check=True)
