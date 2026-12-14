"""Native indexed store snapshot and admission semantics through the host API."""

import struct
from array import array
from pathlib import Path

import pytest

from nca import native
from nca.memory import IndexedStore, PageChange, PageLookup, StoreConflict
from storage_format import descriptor


@pytest.fixture
def store(tmp_path: Path) -> IndexedStore:
    if native.load("indexed_pages") is None:
        pytest.skip("build indexed_pages to exercise native storage")
    return IndexedStore(tmp_path / "store", directory_bytes=136)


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


def test_read_failure_preserves_output(store: IndexedStore, tmp_path: Path) -> None:
    store.create(1, 2, [dict(channel=1, address=i, bytes=b"abc") for i in range(2)])
    points: list[PageLookup] = [dict(channel=1, address=i) for i in range(2)]
    ends = array("q", [9, 9])
    data = bytearray(b"------")
    with pytest.raises(BufferError):
        store.read_into(points, ends, memoryview(data)[:5])
    assert data == b"------" and ends.tolist() == [9, 9]
    with (tmp_path / "store").open("r+b") as stream:
        stream.seek(8195)
        stream.write(b"!")
    with pytest.raises(ValueError, match="damaged"):
        store.read_into(points, ends, data)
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


def test_packed_commits_match_structured(tmp_path: Path, store: IndexedStore) -> None:
    reference = IndexedStore(tmp_path / "reference")
    initial: list[PageChange] = [dict(channel=1, address=0, bytes=b"old"),
                                 dict(channel=2, address=2, bytes=b"keep")]
    first = store.create(1, 1, initial)
    assert reference.create(1, 1, initial) == first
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
    first = store.create(1, 1, [])
    before = (tmp_path / "store").read_bytes()
    with pytest.raises(StoreConflict):
        store.update_encoded(first, 2, array("Q", metadata), b"x")
    assert (tmp_path / "store").read_bytes() == before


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
    # The first leaf belongs to the initial flat manifest, now outside both roots.
    with path.open("r+b") as stream:
        stream.seek(original - 250 * 40 + 32)
        stream.write(b"!")
    with pytest.raises(ValueError, match="damaged"):
        reopened.inspect()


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
