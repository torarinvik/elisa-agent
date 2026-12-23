"""Native record identity, authority, provenance and shared admission."""

from array import array
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Barrier

import pytest

from nca import native
from nca.effects import EffectDenied, effect_scope, expert_scope
from nca.memory import IndexedRecords, IndexedStore, MemoryFull, MemoryRecord, PageLookup, StoreConflict
from nca.retention.history import AcquisitionHistory

BOTH = frozenset({"read", "write"})


@pytest.fixture
def store(tmp_path: Path) -> IndexedStore:
    if native.load("indexed_pages") is None:
        pytest.skip("build indexed_pages for native records")
    return IndexedStore(tmp_path / "store")


def records(store: IndexedStore) -> IndexedRecords:
    return store.records(read_effect="read", write_effect="write")


def test_record_changes_preserve_catalog_fingerprint(store: IndexedStore) -> None:
    initial = store.create_channels(1, 1, capacity_bytes=5000)
    point: list[PageLookup] = [dict(channel=0, address=0)]
    header = bytearray(72)
    store.read_into(point, array("q", [0]), header)
    fingerprint = bytes(range(32))
    header[40:] = fingerprint
    store.update(initial, 2, [dict(channel=0, address=0, bytes=bytes(header))])
    channel = records(store)
    record = MemoryRecord("item", b"first", "a", 1.0)
    with expert_scope(BOTH), effect_scope(BOTH):
        channel.append(record)
        store.read_into(point, array("q", [0]), header)
        assert header[40:] == fingerprint
        assert channel.remove(record.ref) > 0
        store.read_into(point, array("q", [0]), header)
        assert header[40:] == fingerprint


def test_native_record_authority_and_provenance(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    first = MemoryRecord("item", b"first", "a", 1.0)
    second = MemoryRecord("item", b"second", "a", 1.0)
    with pytest.raises(EffectDenied):
        channel.append(first)
    with expert_scope(frozenset({"write"})), effect_scope(BOTH):
        with pytest.raises(EffectDenied):
            channel.scan(limit=1)
        assert channel.append_position(first) == (1, first.ref)
        assert channel.append_position(second) == (2, second.ref)
    with expert_scope(BOTH), effect_scope(frozenset({"read"})):
        assert channel.get(first.ref) == first
        with pytest.raises(EffectDenied):
            channel.remove(first.ref)
    with expert_scope(BOTH), effect_scope(BOTH):
        before = store.inspect()
        with pytest.raises(ValueError, match="parent"):
            channel.append(MemoryRecord("item", b"", "x", 1, ("missing",)))
        with pytest.raises(ValueError, match="different type"):
            channel.append(MemoryRecord("other", b"", "x", 1, (second.ref,), supersedes=second.ref))
        assert store.inspect() == before
        child = MemoryRecord("item", b"new", "a", 2, (first.ref, second.ref, first.ref), supersedes=second.ref)
        assert channel.append_position(child) == (3, child.ref)
        for parent in (first, second):
            with pytest.raises(ValueError, match="parent"):
                channel.remove(parent.ref)
        assert channel.scan(after=1, limit=1) == ((2, second.ref),)
        assert channel.scan(limit=0) == ()
        assert channel.remove(child.ref) == len(child.encode()) + 71
        assert channel.remove(first.ref) == len(first.encode()) + 71
        assert channel.remove(second.ref) == len(second.encode()) + 71
        assert channel.usage() == (0, 0)
        with pytest.raises(KeyError):
            channel.get(second.ref)
        channel.close()
        with pytest.raises(RuntimeError, match="closed"):
            channel.usage()
        assert records(store).append_position(first) == (4, first.ref)


def test_native_shared_capacity(store: IndexedStore) -> None:
    record = MemoryRecord("item", b"value", "a", 1)
    charge = len(record.encode()) + 71
    initial = store.create_channels(1, 1, capacity_bytes=charge)
    store.write_channel(initial, 2, 1, "pages", [dict(address=0, bytes=b"x", key=b"")])
    channel = records(store)
    with expert_scope(BOTH):
        before = store.inspect()
        with pytest.raises(MemoryFull):
            channel.append(record)
        assert store.inspect() == before
        store.forget_channel(before, 3, "pages", 1)
        assert channel.append(record) == record.ref
        full = store.inspect()
        assert channel.append_position(record) == (1, record.ref)
        assert store.inspect() == full and store.read_channel("pages")["used"] == charge
        with pytest.raises(MemoryFull):
            store.write_channel(full, 4, 2, "pages", [dict(address=1, bytes=b"x", key=b"")])
        with pytest.raises(StoreConflict):
            store.write_channel(full, 4, 2, "records", [dict(address=1, bytes=b"", key=b"")])
        assert channel.remove(record.ref) == charge
        assert store.read_channel("pages")["used"] == 0


def test_concurrent_native_duplicates_and_quota(store: IndexedStore) -> None:
    items = [MemoryRecord("item", bytes([i]), "a", 1) for i in range(2)]
    store.create_channels(1, 1, capacity_bytes=len(items[0].encode()) + 71)
    barrier = Barrier(4)

    def append(index: int) -> tuple[int, str] | None:
        channel = records(store)
        with expert_scope(BOTH):
            barrier.wait(timeout=5)
            try:
                return channel.append_position(items[index % 2])
            except MemoryFull:
                return None

    with ThreadPoolExecutor(max_workers=4) as pool:
        outcomes = list(pool.map(append, range(4)))
    with expert_scope(BOTH):
        winner, = records(store).scan(limit=2)
        assert winner[0] == 1 and outcomes.count(winner) == outcomes.count(None) == 2


def test_record_identity_is_checked_independently_of_extent_checksums(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    original = MemoryRecord("item", b"a", "source", 1.0)
    substitute = MemoryRecord("item", b"b", "source", 1.0)
    with expert_scope(BOTH):
        reference = channel.append(original)
        # Fault injection via raw pages preserves length and extent checksum.
        store.update(store.inspect(), 20, [dict(channel=1, address=1, bytes=substitute.encode())])
        with pytest.raises(ValueError, match="digest"):
            channel.get(reference)
        with pytest.raises(ValueError, match="digest"):
            list(channel.get_payloads([reference]))
        with pytest.raises(ValueError, match="digest"):
            list(store.records(read_effect="read", write_effect="write").get_many([reference]))
        with pytest.raises(ValueError, match="digest"):
            store.records(read_effect="read", write_effect="write").replay(limit=1)
        with pytest.raises(ValueError, match="collision"):
            channel.append(original)
        with pytest.raises(ValueError, match="digest"):
            channel.remove(reference)


def test_record_payload_budget_and_missing_later_parent(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    limited = store.records(read_effect="read", write_effect="write", payload_bytes=0)
    with expert_scope(BOTH):
        first = channel.append(MemoryRecord("item", b"one", "source", 1.0))
        missing = MemoryRecord("item", b"missing", "source", 2.0)
        before = store.inspect()
        with pytest.raises(ValueError, match="parent"):
            channel.append(MemoryRecord("item", b"two", "source", 3.0, (first, missing.ref)))
        assert limited.scan(limit=1) == ((1, first),)
        with pytest.raises(BufferError):
            limited.get(first)
        with pytest.raises(BufferError):
            limited.replay(limit=1)
        with pytest.raises(BufferError):
            limited.append(missing)
        assert store.inspect() == before


def test_native_record_digest_vectors(store: IndexedStore) -> None:
    import hashlib

    for length in (0, 1, 3, 55, 56, 63, 64, 65, 119, 120, 127, 128, 129, 4096, 1_000_000):
        data = bytes(range(256)) * (length // 256) + bytes(range(length % 256))
        expected = b"sha256:" + hashlib.sha256(data).hexdigest().encode()
        assert store._kernel.record_reference(data) == expected


def test_raw_removal_rechecks_stored_body(store: IndexedStore, tmp_path: Path) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    original = MemoryRecord("item", b"a", "source", 1.0)
    with expert_scope(BOTH):
        position, reference = records(store).append_position(original)
    receipt = store.inspect()
    path = tmp_path / "store"
    body = original.encode()
    damaged = bytearray(path.read_bytes())
    damaged[damaged.index(body)] ^= 1
    path.write_bytes(damaged)
    with expert_scope(BOTH):
        reader = store.records(read_effect="read", write_effect="write")
        assert reader.scan(limit=1) == ((position, reference),)
        with pytest.raises(ValueError, match="damaged"):
            reader.replay(limit=1)
    change = dict(name=b"records", reference=reference.encode(), encoded=body, remove=position)
    transaction = 2 if receipt["transaction"] != 2 else 3
    with pytest.raises(store._kernel.RootError) as failure:
        store._kernel.change_record(store._path, receipt, transaction, change, store._budget, 4096)
    assert failure.value.code == 1
    assert path.read_bytes() == damaged
    assert store.inspect() == receipt


def test_removal_validates_target_before_oversized_successor(store: IndexedStore, tmp_path: Path) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    first = MemoryRecord("item", b"first", "source", 1)
    last = MemoryRecord("item", b"x" * 512, "source", 2)
    with expert_scope(BOTH):
        records(store).append_many([first, last])
        limited = store.records(read_effect="read", write_effect="write", payload_bytes=len(first.encode()))
        before = store.inspect()
        with pytest.raises(BufferError):
            limited.remove(first.ref)
        assert store.inspect() == before
        path = tmp_path / "store"
        image = bytearray(path.read_bytes())
        image[image.index(first.encode())] ^= 1
        path.write_bytes(image)
        with pytest.raises(ValueError, match="damaged"):
            limited.remove(first.ref)
        assert path.read_bytes() == image
        assert store.inspect() == before


def test_eviction_output_is_bounded_and_matches_owned_result(store: IndexedStore) -> None:
    from array import array

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    first, second = (MemoryRecord("item", bytes([i]), "source", i) for i in range(2))
    with expert_scope(BOTH):
        channel.append_many([first, second])
    requests = [{"reference": item.ref.encode(), "protected": False} for item in (first, second)]
    kernel = store._kernel
    before = store.inspect()
    transaction = 10 if before["transaction"] != 10 else 11
    with pytest.raises(kernel.RootError) as error:
        kernel.evict_records_into(store._path, b"records", transaction, requests, 1, False,
                                  array("Q", [0]), store._budget, 4096)
    assert error.value.code == 6 and store.inspect() == before
    charges = array("Q", [9, 9, 9])
    count = kernel.evict_records_into(store._path, b"records", transaction, requests, 1, False,
                                      charges, store._budget, 4096)
    assert count == 1 and list(charges) == [len(first.encode()) + 71, 0, 9]
    owned = kernel.evict_records(store._path, b"records", transaction + 2, requests[1:], 1, False,
                                  store._budget, 4096)
    assert list(owned) == [len(second.encode()) + 71]


@pytest.mark.parametrize("target, processed", [(0, 0), (1, 1), (2**64 - 1, 2)])
def test_eviction_summary_counts_actual_bytes_and_stops_at_target(
        store: IndexedStore, target: int, processed: int) -> None:
    from array import array

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    items = [MemoryRecord("item", bytes([i]), "source", i) for i in range(2)]
    with expert_scope(BOTH):
        channel.append_many(items)
    charges = array("Q", [99, 99, 99])
    transaction = 13 if store.inspect()["transaction"] != 13 else 14
    summary = store._kernel.evict_text_summary(
        store._path, b"records", transaction, [item.ref for item in items],
        bytes(2), target, False, charges, store._budget, 4096)
    actual = [len(item.encode()) + 71 for item in items[:processed]]
    assert summary == {"processed": processed, "removed": processed, "released": sum(actual)}
    assert list(charges) == actual + [0] * (2 - processed) + [99]
    with expert_scope(BOTH):
        assert channel.usage() == (sum(len(item.encode()) + 71 for item in items[processed:]), 2 - processed)


@pytest.mark.parametrize("source", ["packed", "structured", "text", "summary"])
@pytest.mark.parametrize("forced", [False, True])
def test_eviction_sources_stop_before_missing_and_preserve_output_tail(
        store: IndexedStore, source: str, forced: bool) -> None:
    from array import array

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    items = [MemoryRecord("item", bytes([i]), "source", i) for i in range(4)]
    with expert_scope(BOTH):
        channel.append_many([items[0], items[1], items[3]])
    keys = [item.ref.encode() for item in items]
    flags = bytes([1, 0, 0, 0])
    charges = array("Q", [99]) * 5
    kernel = store._kernel
    transaction = 13 if store.inspect()["transaction"] != 13 else 14
    if source == "summary":
        summary = kernel.evict_text_summary(store._path, b"records", transaction, [item.ref for item in items],
                                            flags, 5000, forced, charges, store._budget, 4096)
        count = summary["processed"]
        assert summary["removed"] == 1 + int(forced)
        assert summary["released"] == sum(charges[:count])
    elif source == "text":
        references = [item.ref for item in items]
        count = kernel.evict_text_into(store._path, b"records", transaction, references,
                                       flags, 5000, forced, charges, store._budget, 4096)
    elif source == "packed":
        count = kernel.evict_encoded_into(store._path, b"records", transaction, b"".join(keys),
                                          flags, 5000, forced, charges, store._budget, 4096)
    else:
        requests = [{"reference": key, "protected": bool(flag)}
                    for key, flag in zip(keys, flags, strict=True)]
        count = kernel.evict_records_into(store._path, b"records", transaction, requests,
                                         5000, forced, charges, store._budget, 4096)
    assert count == 2
    assert list(charges) == [len(items[0].encode()) + 71 if forced else 0,
                             len(items[1].encode()) + 71, 0, 0, 99]
    with expert_scope(BOTH):
        assert channel.get(items[3].ref) == items[3]


def test_encoded_eviction_validates_page_before_removal(store: IndexedStore) -> None:
    from array import array

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    items = [MemoryRecord("item", bytes([i]), "source", i) for i in range(2)]
    with expert_scope(BOTH):
        channel.append_many(items)
    keys = b"".join(item.ref.encode() for item in items)
    before = store.inspect()
    for invalid in (bytes(1), bytes([0, 2])):
        with pytest.raises(store._kernel.RootError) as failure:
            store._kernel.evict_text_into(store._path, b"records", 13, [item.ref for item in items],
                                          invalid, 1, False, array("Q", [0, 0]), store._budget, 4096)
        assert failure.value.code == 1 and store.inspect() == before
    for references, flags in ((keys[:-1], bytes(2)), (keys, bytes(1)), (keys, bytes([0, 2]))):
        with pytest.raises(store._kernel.RootError) as failure:
            store._kernel.evict_encoded_into(store._path, b"records", 13, references, flags,
                                              1, False, array("Q", [0, 0]), store._budget, 4096)
        assert failure.value.code == 1 and store.inspect() == before


@pytest.mark.parametrize("missing", ["", "é" * 35, "x\x00y", "🧩" * 18])
def test_borrowed_eviction_stops_at_missing_text_after_published_prefix(
        store: IndexedStore, missing: str) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    first, second = (MemoryRecord("item", bytes([i]), "source", i) for i in range(2))
    with expert_scope(BOTH):
        channel.append_many([first, second])
        removed: list[str] = []
        with pytest.raises(KeyError) as failure:
            channel.evict_ordered_into([first.ref, missing, second.ref], frozenset(), removed,
                                       forced=True, needed=None)
        assert failure.value.args == (missing,)
        assert removed == [first.ref]
        assert [ref for _, ref, _ in channel.replay(limit=3)] == [second.ref]


def test_fixed_eviction_does_not_redirect_a_string_subclass(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    first, second = (MemoryRecord("item", bytes([i]), "source", i) for i in range(2))

    class Reference(str):
        def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
            return second.ref.encode(encoding, errors)

    with expert_scope(BOTH):
        channel.append_many([first, second])
        removed, _, _ = channel.evict_ordered([Reference(first.ref)], frozenset(), forced=True, needed=1)
        assert removed == (first.ref,)
        assert [ref for _, ref, _ in channel.replay(limit=3)] == [second.ref]


def test_repeated_eviction_rechecks_protection_order_and_authority(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    items = [MemoryRecord("item", bytes([i]), "source", i) for i in range(2)]
    first, second = refs = [item.ref for item in items]
    with expert_scope(BOTH):
        for guard, expected in ((first, second), (first, second), (second, first)):
            channel.append_many(items)
            removed: list[str] = []
            _, kept = channel.evict_ordered_into(refs, frozenset({guard}), removed, forced=False, needed=1)
            assert removed == [expected]
            assert kept == ((first,) if guard == first else ())
        for order in (refs, refs[::-1]):
            channel.append_many(items)
            removed = []
            channel.evict_ordered_into(order, frozenset(), removed, forced=True, needed=1)
            assert removed == order[:1]
    with pytest.raises(EffectDenied):
        channel.evict_ordered_into(refs[::-1], frozenset(), [], forced=True, needed=1)


def test_append_receipts_keep_input_order_across_duplicates(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=100_000)
    channel = records(store)
    items = [MemoryRecord("item", bytes([i]), "source", i) for i in range(64)]
    order = [*range(64), *reversed(range(64)), 0, 63]
    with expert_scope(BOTH):
        receipts = channel.append_many([items[i] for i in order])
        assert receipts == tuple((i + 1, items[i].ref) for i in order)
        assert channel.usage()[1] == len(items)


def test_batch_encode_failure_precedes_publication(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    first = MemoryRecord("item", b"first", "source", 1)
    with expert_scope(BOTH):
        with pytest.raises(UnicodeEncodeError):
            channel.append_many([first, MemoryRecord("item", b"second", "\ud800", 2)])
        assert not list(channel.replay(limit=2))


def test_written_texts_count_by_what_they_say(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)

    class Text(str):
        def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
            raise ValueError("another encoding")

    plain = MemoryRecord("item", b"first", "source", 1)
    odd = MemoryRecord(Text("item"), b"first", Text("source"), 1)
    child = MemoryRecord("item", b"next", "source", 2, (Text(plain.ref),), supersedes=Text(plain.ref))
    assert odd.encode() == plain.encode() == (
        b'{"confidence":null,"observed_at":1,"parents":[],"payload":"6669727374","producer":"source",'
        b'"supersedes":null,"type":"item"}')
    with expert_scope(BOTH):
        assert channel.append_many([odd, plain, child]) == ((1, plain.ref), (1, plain.ref), (2, child.ref))
        assert channel.replay(limit=9) == ((1, plain.ref, plain), (2, child.ref, child))
        assert channel.replay(limit=9)[1:][0][2] == child


def test_a_page_builds_the_records_that_are_asked_for(store: IndexedStore, monkeypatch: pytest.MonkeyPatch) -> None:
    from nca.memory import _record_codec

    store.create_channels(1, 1, capacity_bytes=5000)
    channel, built, build = records(store), [], _record_codec.record
    items = [MemoryRecord("item", bytes([place]), "source", place) for place in range(4)]
    with expert_scope(BOTH):
        channel.append_many(items)
        monkeypatch.setattr(_record_codec, "record", lambda *given: built.append(1) or build(*given))
        page = channel.replay(limit=4)
        assert len(page) == 4 and not built
        assert page[-1][2] == items[-1] and len(built) == 1


def test_a_parent_that_is_no_reference_has_no_encoding() -> None:
    with pytest.raises(ValueError, match="parents"):
        MemoryRecord("item", b"", "source", 1, parents=("missing",)).encode()


def test_bound_append_snapshots_inputs_and_rechecks_authority(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    item = MemoryRecord("item", b"original", "source", 1)
    records = [item]
    append = channel.bind_append(records)
    records.clear()
    with pytest.raises(EffectDenied):
        append()
    with expert_scope(BOTH):
        assert append() == ((1, item.ref),)
        assert append() == ((1, item.ref),)
        channel.remove(item.ref)
        assert append() == ((2, item.ref),)
    channel.close()
    with expert_scope(BOTH), pytest.raises(RuntimeError, match="closed"):
        append()


def test_bound_admission_rechecks_links_and_capacity(store: IndexedStore) -> None:
    parent = MemoryRecord("item", b"first", "source", 1)
    child = MemoryRecord("item", b"next", "source", 2, parents=(parent.ref,))
    capacity = sum(len(item.encode()) + 71 for item in (parent, child))
    store.create_channels(1, 1, capacity_bytes=capacity)
    channel = store.records(read_effect="read", write_effect="write")
    append = channel.bind_append([child, child])
    with expert_scope(BOTH):
        assert channel.bind_append([])() == ()
        with pytest.raises(ValueError, match="parent"):
            append()
        channel.append(parent)
        assert append() == ((2, child.ref), (2, child.ref))
        channel.remove(child.ref)
        channel.append(MemoryRecord("item", b"filler", "source", 3))
        with pytest.raises(MemoryFull):
            append()


def test_bound_frame_checks_boundaries_and_digest_before_publication(store: IndexedStore) -> None:
    from array import array

    store.create_channels(1, 1, capacity_bytes=5000)
    records(store)
    original = MemoryRecord("item", b"payload", "source", 1)
    body = original.encode()
    key = original.ref.encode()
    before = store.inspect()
    kernel = store._kernel
    transaction = 10 if before["transaction"] != 10 else 11
    for ends, keys, data, code in [
        ([len(body), len(body)], key * 2, body * 2, 1),
        ([len(body) + 1], key, body, 1),
        ([len(body)], key[:-1], body, 1),
        ([len(body)], key, body + b"x", 1),
        ([len(body)], key, body.replace(b"source", b"edited"), 10),
    ]:
        with pytest.raises(kernel.RootError) as error:
            kernel.append_bound_records(store._path, b"records", transaction, array("Q", ends),
                                        keys, data, store._budget, 4096)
        assert error.value.code == code
        assert store.inspect() == before


@pytest.mark.parametrize("invalid", [b"Abcd", b"abcG", b"ab:d", b"abc/"])
def test_validation_only_rejects_bad_hex_before_publication(store: IndexedStore, invalid: bytes) -> None:
    import hashlib
    from array import array

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    first = MemoryRecord("item", b"first", "source", 1)
    second = MemoryRecord("item", bytes.fromhex("abcd"), "source", 2)
    body = second.encode().replace(b"abcd", invalid)
    reference = b"sha256:" + hashlib.sha256(body).hexdigest().encode()
    kernel = store._kernel
    before = store.inspect()
    transaction = 10 if before["transaction"] != 10 else 11
    with pytest.raises(kernel.RootError) as error:
        kernel.append_bound_records(store._path, b"records", transaction, array("Q", [len(body)]),
                                    reference, body, store._budget, 4096)
    assert error.value.code == 1
    assert store.inspect() == before

    with expert_scope(BOTH):
        channel.append_many([first, second])
        store.update(store.inspect(), 20, [
            dict(channel=1, address=2, bytes=body),
            dict(channel=2, address=2, bytes=b"\x00" + reference),
        ])
        # The first page stops before decoding the damaged second body.
        assert channel.replay(limit=1) == ((1, first.ref, first),)
        with pytest.raises(ValueError, match="damaged"):
            list(channel._replay_payloads("other", "other", after=0, limit=2))
        with pytest.raises(ValueError, match="damaged"):
            AcquisitionHistory(channel, context="ctx", type_id="other", producer="other", entries=2).refused(b"key")
        with pytest.raises(ValueError, match="damaged"):
            channel.replay(limit=2)
        before = store.inspect()
        with pytest.raises(ValueError, match="damaged"):
            channel.remove(reference.decode())
        assert store.inspect() == before

    query = dict(name=b"records", reference=b"", after=0, limit=2)
    rows = array("Q", [17]) * 4
    keys = bytearray(b"k" * 142)
    payload = bytearray(b"p" * 4096)
    with pytest.raises(kernel.RootError) as error:
        kernel.replay_records_into(store._path, query, rows, keys, payload, store._budget, 4096)
    assert error.value.code == 1
    assert list(rows) == [17] * 4
    assert keys == b"k" * 142
    assert payload == b"p" * 4096


def test_ordered_admission_preserves_duplicates_and_prior_commits(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    first = MemoryRecord("item", b"first", "source", 1)
    child = MemoryRecord("item", b"next", "source", 2, parents=(first.ref,))
    orphan = MemoryRecord("item", b"bad", "source", 3, parents=("sha256:" + "0" * 64,))
    with pytest.raises(EffectDenied):
        channel.append_many([first])
    with expert_scope(BOTH):
        assert channel.append_many([]) == ()
        assert channel.append_many([first, first, child]) == ((1, first.ref), (1, first.ref), (2, child.ref))
        channel.remove(child.ref)
        with pytest.raises(ValueError, match="parent"):
            channel.append_many([child, orphan])
        assert channel.scan(limit=3) == ((1, first.ref), (3, child.ref))
    channel.close()
    with expert_scope(BOTH), pytest.raises(RuntimeError, match="closed"):
        channel.append_many([])


def test_ordered_replacements_keep_individual_publications(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    first, second, third = (MemoryRecord("item", bytes([i]), "ø", i) for i in range(3))
    with pytest.raises(EffectDenied):
        channel.replace_many([])
    with expert_scope(BOTH):
        assert channel.replace_many([]) == ()
        channel.append(first)
        channel.append(second)
        before = store.inspect()
        assert channel.replace_many([(first.ref, third), (third.ref, second)]) == (
            (len(first.encode()) + 71, 3, third.ref), (len(third.encode()) + 71, 2, second.ref))
        assert store.inspect()["generation"] == before["generation"] + 3
        assert channel.scan(limit=3) == ((2, second.ref),)
        with pytest.raises(KeyError) as failure:
            channel.replace_many([(second.ref, first), (third.ref, second), (first.ref, third)])
        assert failure.value.args == (third.ref,)
        assert channel.scan(limit=3) == ((4, first.ref),)
        orphan = MemoryRecord("item", b"", "source", 0, (first.ref,))
        with pytest.raises(ValueError, match="parent"):
            channel.replace_many([(first.ref, orphan)])
        assert channel.usage() == (0, 0)
    channel.close()
    with expert_scope(BOTH), pytest.raises(RuntimeError, match="closed"):
        channel.replace_many([])


def test_removal_keeps_body_in_elisa(store: IndexedStore, monkeypatch: pytest.MonkeyPatch) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    record = MemoryRecord("item", b"payload", "ø🎵", -0.0)
    with expert_scope(BOTH):
        reference = channel.append(record)
        for name in ("read_records", "decode_record", "change_record"):
            monkeypatch.setattr(store._kernel, name, lambda *args: pytest.fail("host record transfer"))
        assert channel.remove(reference) == len(record.encode()) + 71
        with pytest.raises(KeyError):
            channel.remove(reference)


def assert_damaged_projections(channel: IndexedRecords, reference: str) -> None:
    for results in (channel.get_many([reference]), channel.get_payloads([reference]),
                    channel._payload_columns((reference,), slice(None), slice(None), 0, 0)):
        with pytest.raises(ValueError, match="damaged"):
            next(results)


@pytest.mark.parametrize(("original", "invalid"), [
    (b"source", b"bad\xed\xa0\x80"), (b"item", b"it\x00m"), (b"1.0", b"1.1"),
])
def test_projection_and_removal_validate_digest_matched_fields(store: IndexedStore, original: bytes, invalid: bytes) -> None:
    import hashlib

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    record = MemoryRecord("item", b"payload", "source", 2, confidence=1.0)
    with expert_scope(BOTH):
        channel.append(record)
        body = record.encode().replace(original, invalid)
        reference = "sha256:" + hashlib.sha256(body).hexdigest()
        store.update(store.inspect(), 20, [
            dict(channel=1, address=1, bytes=body),
            dict(channel=2, address=1, bytes=b"\x00" + reference.encode()),
        ])
        before = store.inspect()
        assert_damaged_projections(channel, reference)
        with pytest.raises(ValueError, match="damaged"):
            channel.remove(reference)
        assert store.inspect() == before


def test_two_removers_release_one_charge(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    original = MemoryRecord("item", b"payload", "source", 1)
    with expert_scope(BOTH):
        reference = channel.append(original)
    ready = Barrier(2)

    def remove() -> int:
        with expert_scope(BOTH):
            ready.wait(timeout=5)
            try:
                return channel.remove(reference)
            except KeyError:
                return 0

    with ThreadPoolExecutor(max_workers=2) as pool:
        results = [pool.submit(remove) for _ in range(2)]
        assert sorted(result.result() for result in results) == [0, len(original.encode()) + 71]


def test_removal_checks_superseded_parent_before_publication(store: IndexedStore) -> None:
    import hashlib

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    with expert_scope(BOTH):
        first = channel.append(MemoryRecord("item", b"first", "source", 1))
        child = MemoryRecord("item", b"child", "source", 2, (first,), supersedes=first)
        channel.append(child)
        body = child.encode().replace(first.encode(), b"sha256:" + b"0" * 64, 1)
        reference = "sha256:" + hashlib.sha256(body).hexdigest()
        store.update(store.inspect(), 20, [
            dict(channel=1, address=2, bytes=body),
            dict(channel=2, address=2, bytes=b"\x00" + reference.encode()),
        ])
        before = store.inspect()
        assert_damaged_projections(channel, reference)
        with pytest.raises(ValueError, match="damaged"):
            channel.remove(reference)
        assert store.inspect() == before


def test_native_edit_rechecks_untrusted_digest(store: IndexedStore) -> None:
    initial = store.create_channels(1, 1, capacity_bytes=5000)
    original = MemoryRecord("item", b"a", "source", 1.0)
    substitute = MemoryRecord("item", b"b", "source", 1.0)
    change = dict(name=b"records", reference=original.ref.encode(), encoded=substitute.encode(), remove=0)
    with pytest.raises(store._kernel.RootError) as failure:
        store._kernel.change_record(store._path, initial, 2, change, store._budget, 4096)
    assert failure.value.code == 10
    assert store.inspect() == initial


def test_supersession_is_checked_inside_native_edit(store: IndexedStore) -> None:
    import hashlib

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    producer = 'source λ "\\\n\u0000",\"supersedes\":null,\"type\":\"other\"}'
    with expert_scope(BOTH):
        first = channel.append(MemoryRecord("item", b"a", producer, 1))
        second = channel.append(MemoryRecord("pair[item,seq[?a]]", b"b", producer, 2))
    receipt = store.inspect()
    valid = MemoryRecord("pair[item,seq[?a]]", b"c", producer, 3, (first, second, second), supersedes=second)
    wrong = MemoryRecord("pair[item,seq[?b]]", b"c", producer, 3, (first, second), supersedes=second)
    missing = valid.encode().replace(b'"parents":["' + first.encode() + b'","' + second.encode() + b'","'
                                     + second.encode() + b'"]', b'"parents":["' + first.encode() + b'"]')
    for body, code in ((wrong.encode(), 11), (missing, 9), (valid.encode()[:-1], 1)):
        digest = b"sha256:" + hashlib.sha256(body).hexdigest().encode()
        change = dict(name=b"records", reference=digest, encoded=body, remove=0)
        with pytest.raises(store._kernel.RootError) as failure:
            store._kernel.change_record(store._path, receipt, 2, change, store._budget, 4096)
        assert failure.value.code == code
        assert store.inspect() == receipt
    with expert_scope(frozenset({"write"})):
        assert channel.append_position(valid) == (3, valid.ref)


def test_supersession_verifies_parent_digest_and_budget(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    original = MemoryRecord("item", b"a" * 256, "source", 1)
    substitute = MemoryRecord("item", b"b" * 256, "source", 1)
    with expert_scope(BOTH):
        reference = channel.append(original)
        child = MemoryRecord("item", b"", "source", 2, (reference,), supersedes=reference)
        limited = store.records(read_effect="read", write_effect="write", payload_bytes=len(child.encode()))
        before = store.inspect()
        with pytest.raises(BufferError):
            limited.append(child)
        assert store.inspect() == before
        damaged = store.update(before, 20, [dict(channel=1, address=1, bytes=substitute.encode())])
        with pytest.raises(ValueError, match="digest"):
            channel.append(child)
        assert store.inspect() == damaged


def test_record_text_budget_counts_encoded_bytes(store: IndexedStore) -> None:
    parent = MemoryRecord("item", b"", "source", 0).ref
    child = MemoryRecord("item", b"\xff", "ø\x00🎵", -0.0, (parent,), 0.5, parent)
    encoded = child.encode()
    value = store._kernel.decode_record(encoded)
    for budget in range(len(encoded)):
        with pytest.raises(store._kernel.RootError) as failure:
            store._kernel.encode_record(value, budget)
        assert failure.value.code == 6
    assert store._kernel.encode_record(value, len(encoded)) == encoded


@pytest.mark.parametrize("producer", ["ø🎵" * 512, "ø🎵" * 512 + '\x00"\\', '\\' + "ø🎵" * 512])
def test_native_codec_preserves_long_producer_bytes(store: IndexedStore, producer: str) -> None:
    encoded = MemoryRecord("item", b"", producer, 1).encode()
    value = store._kernel.decode_record(encoded)
    assert value["producer"] == producer.encode()
    assert store._kernel.encode_record(value, len(encoded)) == encoded


@pytest.mark.parametrize(("observed", "confidence"), [
    (1, None), (1.0, 0), (-0.0, -0.0), (2**64, 1.0), (1e-7, 0.5),
    (10**308, 0.0001), (-10**308, 1e-5), (1e15, 0.0), (1e16, 1.0),
    (5e-324, 1), (1.7976931348623157e308, None), (True, False),
])
def test_native_codec_identity(store: IndexedStore, monkeypatch: pytest.MonkeyPatch,
                               observed: float, confidence: float | None) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    producer = bytes(range(128)).decode() + "ø🎵"
    record = MemoryRecord("item", bytes(range(256)), producer, observed, confidence=confidence)
    encoded, reference = record.encode(), record.ref
    value = store._kernel.decode_record(encoded)
    assert store._kernel.encode_record(value, len(encoded)) == encoded
    with pytest.raises(store._kernel.RootError) as error:
        store._kernel.encode_record(value, len(encoded) - 1)
    assert error.value.code == 6

    monkeypatch.setattr(MemoryRecord, "encode", lambda self: pytest.fail("Python record encoding"))
    channel = store.records(read_effect="read", write_effect="write")
    with expert_scope(BOTH), effect_scope(BOTH):
        assert channel.append_many([record, record]) == ((1, reference), (1, reference))
        assert channel.append(record) == reference
        ordered, = channel.get_many((reference,))
        replayed, = channel.replay(limit=1)
        for result in (channel.get(reference), ordered, replayed[2]):
            assert result == record
            assert repr(result.observed_at) == repr(observed)
            assert repr(result.confidence) == repr(confidence)


def test_selected_replay_charges_skipped_rows_and_matches_decoded_producers(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=50000)
    producer = 'λ"\n\x00'
    other = MemoryRecord("item", b"unrelated", "other", 1)
    empty = MemoryRecord("item", b"", producer, 2)
    wrong = MemoryRecord("other", b"wrong", producer, 3)
    channel = records(store)
    with pytest.raises(EffectDenied):
        list(channel._replay_payloads("item", producer, after=0, limit=3))
    with expert_scope(BOTH):
        channel.append_many((other, empty, wrong))
        assert list(channel._replay_payloads("item", producer, after=0, limit=3)) == [
            (2, empty.ref, b""), (3, None, b"")]
        small = store.records(read_effect="read", write_effect="write", payload_bytes=len(other.encode()))
        assert list(small._replay_payloads("item", producer, after=0, limit=3)) == [(1, None, b"")]
        channel.close()
        with pytest.raises(RuntimeError, match="closed"):
            list(channel._replay_payloads("item", producer, after=0, limit=3))


def test_verified_ancestry_preserves_order_duplicates_and_empty_rows(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=50000)
    channel = records(store)
    first = MemoryRecord("item", b"a", "source", 1)
    second = MemoryRecord("item", b"b", "source", 2)
    parents = (first.ref, second.ref, first.ref)
    children = (
        MemoryRecord("item", b"c", "source", 3, parents),
        MemoryRecord("item", b"d", "source", 4, parents, supersedes=second.ref),
        MemoryRecord("item", b"e", "source", 5),
        MemoryRecord("item", b"f", "source", 6, (second.ref, first.ref, first.ref), supersedes=second.ref),
    )
    with expert_scope(BOTH):
        channel.append_many((first, second, *children))
        ordered = tuple(channel.get_many(tuple(child.ref for child in children)))
        replayed = tuple(row[2] for row in channel.replay(after=2, limit=4))
    for batch in (ordered, replayed):
        assert batch == children
        assert batch[0].parents is batch[1].parents
        assert batch[1].supersedes is batch[1].parents[1]
        assert batch[3].supersedes is batch[3].parents[0]
    assert ordered[0].parents is not replayed[0].parents


def test_verified_record_projection_covers_public_fields(store: IndexedStore) -> None:
    from dataclasses import FrozenInstanceError, fields

    store.create_channels(1, 1, capacity_bytes=50000)
    channel = records(store)
    parent = MemoryRecord("nested[?x]", b"original", "source", 1)
    child = MemoryRecord(parent.type_id, b"revision", "λ", -0.0, (parent.ref,), 0.25, parent.ref)
    with expert_scope(BOTH):
        channel.append_many((parent, child))
        values = (channel.get(child.ref), *channel.get_many((child.ref, child.ref)),
                  channel.replay(limit=2)[1][2])
        assert len({id(value) for value in values}) == len(values)
        for value in values:
            assert value is not None
            assert vars(value) == {field.name: getattr(child, field.name) for field in fields(MemoryRecord)}
            assert value.encode() == child.encode()
            with pytest.raises(FrozenInstanceError):
                setattr(value, "payload", b"changed")


@pytest.mark.parametrize("type_id", ["", "a b", "a[]", "?a[b]", "a[b,]", "a[b", "a]", "a[ b]", "λ"])
def test_native_projection_rejects_noncanonical_types(store: IndexedStore, type_id: str) -> None:
    with pytest.raises(ValueError):
        MemoryRecord(type_id, b"", "source", 1)
    body = MemoryRecord("item", b"", "source", 1).encode()
    with pytest.raises(store._kernel.RootError) as error:
        store._kernel.decode_record(body.replace(b'"item"', b'"' + type_id.encode() + b'"'))
    assert error.value.code == 1


def test_record_runs_compare_all_metadata_and_preserve_missing_prefix(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=50000)
    channel = records(store)
    first, second = (MemoryRecord("item", bytes([i]), "source", i) for i in range(2))
    parents = (first.ref, second.ref)
    items = (
        MemoryRecord("item", b"a", "source", 0.0),
        MemoryRecord("item", b"b", "source", 0.0),
        MemoryRecord("item", b"c", "source", -0.0),
        MemoryRecord("item", b"d", "source", -0.0, parents),
        MemoryRecord("item", b"e", "source", -0.0, parents, supersedes=first.ref),
        MemoryRecord("item", b"f", "source", -0.0, parents, supersedes=first.ref),
        MemoryRecord("item", b"g", "source", -0.0, parents[::-1], supersedes=first.ref),
    )
    with expert_scope(BOTH):
        channel.append_many((first, second, *items))
        refs = tuple(item.ref for item in items)
        page = store._kernel.lookup_record_runs(
            store._path, b"records", (*refs, "missing", refs[0]), store._budget, 50000)
        assert page["missing"]
        assert [run["length"] for run in page["runs"]] == [2, 1, 1, 2, 1]
        assert list(page["values"]) == [item.payload for item in items]
        assert tuple(record.ref for record in channel.get_many(refs)) == refs


def test_record_runs_own_escaped_metadata_across_growth(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=500000)
    channel = records(store)
    roots = tuple(MemoryRecord("item", bytes([i]), "source", i) for i in range(8))
    parents = tuple(root.ref for root in roots)
    items = tuple(
        MemoryRecord("item", bytes([i]), f'λ\n"{i // 2}', i // 2, parents, supersedes=parents[0])
        for i in range(128)
    )
    with expert_scope(BOTH):
        channel.append_many((*roots, *items))
        refs = tuple(item.ref for item in items)
        page = store._kernel.lookup_record_runs(
            store._path, b"records", refs, store._budget, 500000)
        assert [run["length"] for run in page["runs"]] == [2] * 64
        assert tuple(channel.get_many(refs)) == items


def test_page_metadata_changes_independently_across_records(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=50000)
    channel = records(store)
    producer = 'λ\n"\x00'
    items = (
        MemoryRecord("pair[item,seq[?a]]", b"first", producer, 1),
        MemoryRecord("pair[item,seq[?a]]", b"second", "other", 1.0),
        MemoryRecord("seq[item]", b"third", "other", 1.0, confidence=0.5),
        MemoryRecord("seq[item]", b"fourth", producer, 2, confidence=0.5),
    )
    with expert_scope(BOTH):
        keys = tuple(reference for _, reference in channel.append_many(items))
        decoded = tuple(channel.get_many((*keys, keys[-1], keys[0])))
        assert decoded == (*items, items[-1], items[0])
        assert decoded[3] is not decoded[4]
        assert tuple(record.ref for record in decoded) == (*keys, keys[-1], keys[0])
        assert tuple(record for _, _, record in channel.replay(limit=4)) == items


def test_page_numbers_preserve_token_identity_and_independent_results(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=50000)
    channel = records(store)
    tokens = (0, 0.0, -0.0, False, 1, True, 1.0, 5e-324)
    items = [MemoryRecord("item", bytes([i]), "source", number, confidence=confidence)
             for i, (number, confidence) in enumerate(zip(tokens, reversed(tokens), strict=True))]
    with expert_scope(BOTH):
        channel.append_many(items)
        keys = tuple(item.ref for item in items for _ in range(2))
        decoded = tuple(channel.get_many(keys))
        assert tuple(item.ref for item in decoded) == keys
        assert decoded[0] is not decoded[1]
        assert [item.ref for _, _, item in channel.replay(limit=len(items))] == list(keys[::2])


@pytest.mark.parametrize(("field", "token"), [
    ("observed_at", b""), ("observed_at", b"null"), ("observed_at", b"-0"),
    ("observed_at", b"+1"), ("observed_at", b"1_0"), ("observed_at", b" 1"),
    ("observed_at", b"01"), ("observed_at", b"1.00"), ("observed_at", b"1e+15"),
    ("observed_at", b"9" * 309), ("observed_at", b"1e309"), ("observed_at", b"nan"),
    ("observed_at", b"1.0\x00"), ("confidence", b"-1"), ("confidence", b"2"),
    ("confidence", b"-5e-324"), ("confidence", b"1.0000000000000002"),
])
def test_native_codec_rejects_invalid_numbers(store: IndexedStore, field: str, token: bytes) -> None:
    body = MemoryRecord("item", b"", "source", 1, confidence=1).encode()
    key = b'"' + field.encode() + b'":'
    assert key + b"1," in body
    with pytest.raises(store._kernel.RootError) as error:
        store._kernel.decode_record(body.replace(key + b"1,", key + token + b","))
    assert error.value.code == 1


@pytest.mark.parametrize(("original", "invalid"), [
    (b"abcd", b"ABCD"), (b"abcd", b"ab0"), (b"abcd", b"abgg"),
    (br"\n", br"\u000a"), (br"\n", br"\u001"), (br"\n", br"\q"),
    (b"[]", b'["short"]'), (b"[]", b'["' + b"x" * 71 + b'"]'),
])
def test_native_codec_rejects_invalid_fields(store: IndexedStore, original: bytes, invalid: bytes) -> None:
    body = MemoryRecord("item", bytes.fromhex("abcd"), "\n", 1).encode()
    assert original in body
    with pytest.raises(store._kernel.RootError) as error:
        store._kernel.decode_record(body.replace(original, invalid))
    assert error.value.code == 1


def test_native_decoder_checks_producer_and_supersession(store: IndexedStore) -> None:
    first = MemoryRecord("item", b"a", "source", 1).ref
    second = MemoryRecord("item", b"b", "source", 2).ref
    body = MemoryRecord("item", b"c", "source", 3, (first, second), supersedes=second).encode()
    assert store._kernel.decode_record(body)["supersedes"] == second.encode()
    for invalid in (body.replace(b'"source"', b'""'),
                    body.replace(second.encode(), first.encode(), 1)):
        with pytest.raises(store._kernel.RootError) as error:
            store._kernel.decode_record(invalid)
        assert error.value.code == 1


def test_parent_validation_continues_after_supersession_match(store: IndexedStore) -> None:
    first, second = (MemoryRecord("item", data, "source", 1).ref for data in (b"a", b"b"))
    body = MemoryRecord("item", b"c", "source", 2, (first, second, first), supersedes=first).encode()
    decode = store._kernel.decode_record
    assert tuple(decode(body)["parents"]) == (first.encode(), second.encode(), first.encode())
    start = body.index(second.encode())
    for position in (start - 2, start - 1, start, start + 70, start + 71):
        with pytest.raises(store._kernel.RootError) as error:
            decode(body[:position] + b"X" + body[position + 1:])
        assert error.value.code == 1


def test_replay_page_limits_and_cursor(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    first = MemoryRecord("item", b"a", "x", 1)
    second = MemoryRecord("item", b"b", "x", 2, (first.ref,), supersedes=first.ref)
    third = MemoryRecord("item", b"c", "x", 3)
    channel = store.records(read_effect="read", write_effect="write",
                            payload_bytes=len(first.encode()) + len(second.encode()))
    with pytest.raises(EffectDenied):
        channel.replay(limit=1)
    with expert_scope(BOTH):
        channel.append(first)
        deleted = channel.append(MemoryRecord("item", b"removed", "x", 0))
        channel.append(second)
        channel.append(third)
        channel.remove(deleted)
        assert channel.replay(limit=0) == ()
        assert channel.replay(limit=1) == ((1, first.ref, first),)
        assert channel.replay(limit=4) == ((1, first.ref, first), (3, second.ref, second))
        assert channel.replay(after=3, limit=4) == ((4, third.ref, third),)
        assert channel.replay(after=4, limit=4) == ()
        with pytest.raises(ValueError):
            channel.replay(after=-1, limit=1)
        channel.close()
        with pytest.raises(RuntimeError):
            channel.replay(limit=1)


def test_history_replays_native_records(store: IndexedStore, monkeypatch: pytest.MonkeyPatch) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    history = AcquisitionHistory(channel, context="ctx", type_id="item", producer="host", entries=2)
    with expert_scope(BOTH):
        history.reserve(b"a")
        channel.append(MemoryRecord("item", b'{"kind":"refusal","key":"61"}', "host", 1))
        monkeypatch.setattr(channel, "scan", lambda **_: pytest.fail("metadata-only scan"))
        assert history.refused(b"a")
        assert not history.refused(b"b")


def test_reference_checksum_collision_is_not_identity(store: IndexedStore) -> None:
    from storage_format import checksum

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    first = MemoryRecord("item", b"a", "source", 1.0)
    # Solve the linear CRC equations over the low two bits of each ASCII digit.
    collision = "sha256:0000000000000000000000000000000103201312123111012331202112220302"
    assert collision != first.ref
    assert checksum(collision.encode()) == checksum(b"\0" + first.ref.encode())
    with expert_scope(BOTH):
        channel.append(first)
        before = store.inspect()
        with pytest.raises(KeyError):
            channel.get(collision)
        reader = store.records(read_effect="read", write_effect="write")
        with pytest.raises(KeyError):
            list(reader.get_many([collision]))
        pending = reader.get_many([first.ref, collision])
        assert next(pending) == first
        with pytest.raises(KeyError) as missing:
            next(pending)
        assert missing.value.args == (collision,)
        with pytest.raises(ValueError, match="parent"):
            channel.append(MemoryRecord("item", b"child", "source", 2, (collision,)))
        assert store.inspect() == before
        assert channel.get(first.ref) == first


def test_point_lookup_rejects_duplicate_metadata_bindings(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    with expert_scope(BOTH):
        first = channel.append(MemoryRecord("item", b"a", "source", 1.0))
        channel.append(MemoryRecord("item", b"b", "source", 2.0))
        store.update(store.inspect(), 20, [dict(channel=2, address=2, bytes=b"\0" + first.encode())])
        with pytest.raises(ValueError, match="damaged"):
            channel.get(first)
        with pytest.raises(ValueError, match="damaged"):
            list(store.records(read_effect="read", write_effect="write").get_many([first]))


def test_lookup_recovers_batch_size_after_a_large_record(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=50000)
    large = MemoryRecord("item", b"x" * 8192, "source", 1.0)
    small = [MemoryRecord("item", bytes([i]) * 64, "source", 2.0) for i in range(32)]
    requested = [large, *small, *small]
    keys = tuple(item.ref for item in requested)
    budget = len(large.encode())
    channel = store.records(read_effect="read", write_effect="write", payload_bytes=budget)
    with expert_scope(BOTH):
        records(store).append_many([large, *small])
        pages = list(channel.payload_pages(keys))
        assert list(pages[0]) == [large.payload]
        assert [len(page) for page in pages] == [1, 64]
        assert [value for page in pages for value in page] == [item.payload for item in requested]
        assert list(channel.get_many(keys)) == requested

        columns = list(channel._payload_columns(keys, slice(0, 1), slice(1, 3), 5, 9))
        assert len(columns) == 2
        offset = 0
        for page in columns:
            assert page is not None
            left, left_ends, right, right_ends = page
            stop = offset + len(left_ends)
            assert left == b"".join(item.payload[:1] for item in requested[offset:stop])
            assert right == b"".join(item.payload[1:3] for item in requested[offset:stop])
            assert list(left_ends) == [5 + i for i in range(offset + 1, stop + 1)]
            assert list(right_ends) == [9 + 2 * i for i in range(offset + 1, stop + 1)]
            offset = stop
        assert offset == len(keys)


def test_ordered_lookup_pages_check_authority_and_missing_positions(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    first = MemoryRecord("item", b"a", "source", 1.0)
    second = MemoryRecord("item", b"b", "source", 2.0)
    channel = store.records(read_effect="read", write_effect="write", payload_bytes=2 * len(first.encode()))
    with expert_scope(BOTH):
        assert list(channel.get_many([])) == []
        with pytest.raises(KeyError):
            list(channel.get_many([first.ref]))
        channel.append(first)
        channel.append(second)
        query = [second.ref, second.ref, first.ref, second.ref, first.ref]
        assert list(channel.get_many(query)) == [second, second, first, second, first]
        assert list(channel.get_payloads(query)) == [b"b", b"b", b"a", b"b", b"a"]
        partial = channel.get_payloads([first.ref, "missing", second.ref])
        assert next(partial) == b"a"
        with pytest.raises(KeyError, match="missing"):
            next(partial)
        pages = channel.payload_pages(query)
        assert list(next(pages)) == [b"b", b"b"]
        payloads = channel.get_payloads(query)
        assert next(payloads) == b"b"
        pending = channel.get_many(query)
        assert next(pending) == second
        limited = store.records(read_effect="read", write_effect="write", payload_bytes=1)
        with pytest.raises(BufferError):
            list(limited.get_many(query))
        with pytest.raises(BufferError):
            list(limited.get_payloads(query))
    with pytest.raises(EffectDenied):
        next(pages)
    with pytest.raises(EffectDenied):
        next(payloads)
    with pytest.raises(EffectDenied):
        next(pending)
    with expert_scope(BOTH):
        pending = channel.get_many(query)
        assert next(pending) == second
        channel.close()
        with pytest.raises(RuntimeError):
            next(pending)


def test_typed_append_preserves_original_position_and_transaction(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    first = MemoryRecord("item", b"first", "source", 1)
    second = MemoryRecord("item", b"second", "source", 2)
    with expert_scope(BOTH):
        assert channel.append_position(first) == (1, first.ref)
        assert channel.append_position(second) == (2, second.ref)
        before = store.inspect()
        assert channel.append_position(first) == (1, first.ref)
        assert store.inspect() == before
        held: list[object] = []
        third = store._kernel.read_memories((MemoryRecord("item", b"third", "source", 3),), held)
        for transaction in (0, before["transaction"]):
            with pytest.raises(store._kernel.RootError) as failed:
                store._kernel.append_record_columns(store._path, b"records", transaction, third, store._budget, 4096)
            assert failed.value.code == 3
            assert store.inspect() == before
        channel.close()
        with pytest.raises(RuntimeError):
            channel.append(first)


def test_concurrent_typed_appends_keep_every_position(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=100000)
    barrier = Barrier(4)

    def writer(index: int) -> list[tuple[int, str]]:
        channel = records(store)
        with expert_scope(BOTH):
            barrier.wait(timeout=5)
            return [channel.append_position(MemoryRecord("item", bytes([index, step]), "source", step))
                    for step in range(8)]

    with ThreadPoolExecutor(max_workers=4) as pool:
        batches = list(pool.map(writer, range(4)))
    expected = sorted(row for batch in batches for row in batch)
    assert [position for position, _ in expected] == list(range(1, 33))
    with expert_scope(BOTH):
        assert records(store).scan(limit=33) == tuple(expected)


def test_shifted_record_runs_survive_compaction_and_checkpoint(store: IndexedStore, tmp_path: Path) -> None:
    import struct

    path = tmp_path / "store"
    store.create_channels(1, 1, capacity_bytes=100000)
    channel = records(store)
    with expert_scope(BOTH):
        items = [MemoryRecord("item", bytes([i]), "source", i) for i in range(128)]
        for item in items:
            channel.append(item)
        channel.remove(items.pop(17).ref)
        receipt = store.inspect()
        image = path.read_bytes()
        offset, size = struct.unpack_from("<QQ", image, (receipt["generation"] % 2) * 4096 + 32)
        assert image[offset:offset + 8] == b"NCAPAGE\x03"
        assert size < 40 * receipt["entries"] // 2
        compact = tmp_path / "compact"
        assert store.compact_to(compact, receipt) == receipt
        assert [row[2] for row in IndexedStore(compact).records(
            read_effect="read", write_effect="write").replay(limit=128)] == items
        # The streaming checkpoint writer repacks short interior runs.
        metadata = b"\0" + items[0].ref.encode()
        store.update(receipt, 42, [dict(channel=2, address=1, bytes=metadata)])
        reopened = IndexedStore(path).records(read_effect="read", write_effect="write")
        assert [row[2] for row in reopened.replay(limit=128)] == items


def test_text_and_byte_lookup_share_order_and_missing_prefix(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    with expert_scope(BOTH):
        ref = channel.append(MemoryRecord("item", b"\x00a", "source", 1.0))
    kernel = store._kernel
    for text, binary in ((kernel.lookup_text_records, kernel.lookup_records),
                         (kernel.lookup_text_payloads, kernel.lookup_payloads)):
        for keys in ((), (ref,), (ref, ref), (ref, ref + "\x00", ref), ("ø", ref), ("",)):
            expected = binary(store._path, b"records", [key.encode() for key in keys], store._budget, 4096)
            assert text(store._path, b"records", keys, store._budget, 4096) == expected


@pytest.mark.parametrize("operation", ["get", "get_many", "get_payloads", "payload_pages", "columns"])
def test_reference_encoding_can_close_channel_before_lookup(store: IndexedStore, operation: str) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    item = MemoryRecord("item", b"data", "source", 1.0)

    class ClosingReference(str):
        def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
            channel.close()
            return super().encode(encoding, errors)

    key = ClosingReference(item.ref)
    with expert_scope(BOTH):
        channel.append(item)
        with pytest.raises(RuntimeError, match="record channel is closed"):
            if operation == "get":
                channel.get(key)
            elif operation == "columns":
                next(channel._payload_columns((key,), slice(None), slice(None), 0, 0))
            else:
                next(getattr(channel, operation)((key,)))


@pytest.mark.parametrize("operation", ["remove", "evict"])
def test_closed_during_packing_does_not_publish(store: IndexedStore, operation: str) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)
    first = MemoryRecord("item", b"first", "source", 1.0)

    class ClosingText(str):
        def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
            channel.close()
            return super().encode(encoding, errors)

    key = ClosingText(first.ref)
    with expert_scope(BOTH):
        channel.append(first)
        before = store.inspect()
        with pytest.raises(RuntimeError, match="record channel is closed"):
            if operation == "remove":
                channel.remove(key)
            else:
                channel.evict_ordered([key, "short"], frozenset(), forced=True, needed=1)
        assert store.inspect() == before
        assert records(store).get(first.ref) == first


def test_empty_encoded_reference_never_selects_a_scan(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = records(store)

    class EmptyEncoding(str):
        def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
            return b""

    with expert_scope(BOTH):
        channel.append(MemoryRecord("item", b"first", "source", 1.0))
        key = EmptyEncoding("missing")
        with pytest.raises(KeyError):
            channel.get(key)
        with pytest.raises(KeyError):
            next(channel.get_many((key,)))


def test_ordered_lookup_matches_scalar_reference_encoding(store: IndexedStore) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    first, second = (MemoryRecord("item", bytes([i]), "source", i) for i in range(2))

    class Reference(str):
        def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
            return second.ref.encode(encoding, errors)

    with expert_scope(BOTH):
        channel.append_many([first, second])
        keys = (first.ref, Reference(first.ref))
        assert list(channel.get_many(keys)) == [channel.get(key) for key in keys] == [first, second]
        assert list(channel.get_payloads(keys)) == [first.payload, second.payload]
        page, = channel._payload_columns(keys, slice(None), slice(None), 5, 5)
        assert page is not None
        assert page[0] == page[2] == first.payload + second.payload
        assert list(page[1]) == list(page[3]) == [6, 7]


@pytest.mark.parametrize(("left", "right"), [
    (slice(5, 8), slice(1, 3)),
    (slice(3, 7), slice(4, None)),
    (slice(2, 5), slice(2, 5)),
    (slice(2, 5), slice(1 << 62, None)),
    (slice(None, 0), slice(None)),
    (slice(None), slice(0, 0)),
    (slice(0, 0), slice(0, 0)),
])
def test_column_decode_preserves_absolute_windows(store: IndexedStore, left: slice, right: slice) -> None:
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    values = b"abcdef", b"0123456789"
    with expert_scope(BOTH):
        keys = tuple(channel.append(MemoryRecord("item", data, "source", i)) for i, data in enumerate(values))
        page, = channel._payload_columns(keys, left, right, 5, 9)
    if any(not value[part] for value in values for part in (left, right)):
        assert page is None
        return
    assert page is not None
    for part, start, data, ends in ((left, 5, page[0], page[1]), (right, 9, page[2], page[3])):
        first, second = (value[part] for value in values)
        assert data == first + second
        assert list(ends) == [start + len(first), start + len(data)]


def test_column_preflight_preserves_offsets_and_missing_prefix(store: IndexedStore) -> None:
    from array import array

    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    with expert_scope(BOTH):
        keys = tuple(channel.append(MemoryRecord("item", data, "source", i))
                     for i, data in enumerate((b"abc", b"d")))
        pages = channel._payload_columns((*keys, "missing"), slice(None), slice(None), 0, 3)
        page = next(pages)
        assert page is not None and page[0] == page[2] == b"abcd"
        assert list(page[1]) == [3, 4] and list(page[3]) == [6, 7]
        with pytest.raises(KeyError, match="missing"):
            next(pages)
        denied = channel._payload_columns(keys, slice(None), slice(None), 0, 0)
        next(denied)
    with pytest.raises(EffectDenied):
        next(denied)

    left, right = array("q", [-1, -1]), array("q", [-2, -2])
    full = dict(first=0, stop=3, start=0)
    for target, capacity in ((dict(full, start=2**63 - 4), right), (dict(full, start=1), array("q", [-2]))):
        with pytest.raises(store._kernel.RootError):
            store._kernel.lookup_columns(store._path, b"records", keys, full, target,
                                         left, capacity, store._budget, 4096)
        assert list(left) == [-1, -1] and list(capacity) == [-2] * len(capacity)
    result = store._kernel.lookup_columns(store._path, b"records", keys, full, dict(full, first=1),
                                          left, right, store._budget, 4096)
    assert result["empty"] and list(left) == [-1, -1] and list(right) == [-2, -2]
    # Both selections clip to empty, but distinct requests still require two buffers.
    with pytest.raises(store._kernel.RootError) as error:
        store._kernel.lookup_columns(store._path, b"records", keys, dict(full, first=5, stop=0),
                                     dict(full, first=5), left, array("q"), store._budget, 4096)
    assert error.value.code == 6 and list(left) == [-1, -1]
