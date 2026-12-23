"""Durable scoped refusal replay and unique statistical spending (§20.17)."""

import json
import random
from collections import OrderedDict
from collections.abc import Hashable, Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any
from functools import partial

import pytest

from nca.abi import Contract, Module
from nca.effects import EffectDenied
from nca.memory import MemoryFull, MemoryRecord, StoreConflict
from nca.learning.affine import fit_affine
from nca.retention.acquisition import CertifiedAcquirer
from nca.retention.history import AcquisitionHistory
from nca.objects import canonical
from nca.retention.sampled import decision_level, required_cases
from nca.retention.screening import ScreenResult
from test_acquisition_screening import make_screen
from test_memory import authority, store


def no_fit(contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]
           ) -> Module | None:
    return None


def conflicting(contract: Contract, count: int) -> list[tuple[Any, Any]]:
    return [(0, i % 2) for i in range(count)]


def history(path: Path, context: str = "context-1", entries: int = 100) -> AcquisitionHistory:
    return AcquisitionHistory(store(path), context=context, type_id="record", producer="host",
                              entries=entries)


def acquirer(log: AcquisitionHistory) -> CertifiedAcquirer:
    return CertifiedAcquirer(no_fit, conflicting, train=4096, tolerance=0.05, confidence=0.05,
                              screen=make_screen(), history=log)


def test_refusal_survives_restart_without_new_labels_or_decisions(tmp_path: Path) -> None:
    path = tmp_path / "history.sqlite"
    first = acquirer(history(path))
    assert first.history is not None
    contract = Contract(("a",), "b")
    with authority():
        assert first(contract) is None
        assert first.labels == 64 and first.decisions == 1
        first.history.memory.close()
        second = acquirer(history(path))
        assert second.history is not None
        assert second(contract) is None
        assert second.labels == second.decisions == 0 and second.cache_hits == 1
        second.history.memory.close()


def test_scope_keys_distinguish_all_semantic_parameters(tmp_path: Path) -> None:
    log = history(tmp_path / "history.sqlite")
    contract = Contract(("a",), "b", slots=((("c",), "d"),), relevant=((0,),))
    base = log.key(contract, 0.05, 0.05, make_screen().confidence)
    variants = [Contract(("b",), "b", contract.slots, contract.relevant),
                Contract(("a",), "c", contract.slots, contract.relevant),
                Contract(("a",), "b"),
                Contract(("a",), "b", contract.slots)]
    assert all(log.key(c, 0.05, 0.05, make_screen().confidence) != base for c in variants)
    assert log.key(contract, 0.1, 0.05, make_screen().confidence) != base
    assert log.key(contract, 0.05, 0.1, make_screen().confidence) != base
    assert log.key(contract, 0.05, 0.05, None) != base
    log.context = "context-2"
    assert log.key(contract, 0.05, 0.05, make_screen().confidence) != base
    log.memory.close()


def test_keys_have_the_bytes_that_stores_hold(tmp_path: Path) -> None:
    log = history(tmp_path / "history.sqlite", 'a "b"\\\t\x01\x7f é λ')
    contract = Contract(("x", "list[y]"), "z", slots=(((), "q"), (("p", "r"), "s")), relevant=((), (1, 0)))
    written = (
        '{"confidence":"0x0.0000000000001p-1022","context":"a \\"b\\"\\\\\\t\\u0001\x7f é λ",'
        '"contract":{"inputs":["x","list[y]"],"output":"z","relevant":[[],[1,0]],"slots":[[[],"q"],[["p","r"],"s"]]},'
        '"screening":"3602879701896397/72057594037927936","tolerance":"0x1.999999999999ap-5","version":1}')
    assert log.key(contract, 0.05, 5e-324, Fraction(0.05)) == written.encode()
    assert log.key(Contract((), "z"), 0.5, 1e300, None) == (
        '{"confidence":"0x1.7e43c8800759cp+996","context":"a \\"b\\"\\\\\\t\\u0001\x7f é λ",'
        '"contract":{"inputs":[],"output":"z","relevant":[],"slots":[]},'
        '"screening":"None","tolerance":"0x1.0000000000000p-1","version":1}').encode()
    with pytest.raises(ValueError):
        log.key(contract, float("nan"), 0.05, None)
    log.memory.close()


def test_context_change_retries_but_does_not_reset_spending(tmp_path: Path) -> None:
    path = tmp_path / "history.sqlite"
    with authority():
        first = acquirer(history(path))
        assert first.history is not None and first.screen is not None
        first(Contract(("a",), "b"))
        assert first.screen.last is not None
        original = first.screen.last.level
        first.history.memory.close()
        second = acquirer(history(path, "new-distribution"))
        assert second.history is not None and second.screen is not None
        second(Contract(("a",), "b"))
        assert second.labels == 64 and second.screen.last is not None
        assert second.screen.last.level < original
        assert second.screen.last.level == second.screen.confidence / 12
        second.history.memory.close()


def test_reservations_are_unique_across_handles_eviction_and_restart(tmp_path: Path) -> None:
    path = tmp_path / "history.sqlite"
    one, two = history(path), history(path)
    with authority():
        a, ref = one.reserve(b"key")
        b, _ = two.reserve(b"key")
        assert b > a
        one.memory.remove(ref)
        one.memory.close()
        one = history(path)
        c, _ = one.reserve(b"key")
        assert c > b
    one.memory.close()
    two.memory.close()


def test_evicted_refusal_retries_with_a_smaller_level(tmp_path: Path) -> None:
    log = history(tmp_path / "history.sqlite")
    acquire = acquirer(log)
    assert acquire.screen is not None
    contract = Contract(("a",), "b")
    with authority():
        acquire(contract)
        assert acquire.screen.last is not None
        level = acquire.screen.last.level
        rows = log.memory.scan(limit=10)
        log.memory.remove(rows[-1][1])
        acquire(contract)
        assert acquire.cache_hits == 0 and acquire.labels == 128
        assert acquire.screen.last.level < level
    log.memory.close()


def test_full_storage_stops_before_sampling(tmp_path: Path) -> None:
    log = AcquisitionHistory(store(tmp_path / "tiny.sqlite", capacity=0), context="ctx",
                             type_id="record", producer="host", entries=1)
    acquire = acquirer(log)
    with authority(), pytest.raises(MemoryFull):
        acquire(Contract(("a",), "b"))
    assert acquire.labels == acquire.decisions == 0
    log.memory.close()


def test_training_failure_is_not_cached_as_impossibility(tmp_path: Path) -> None:
    log = history(tmp_path / "history.sqlite")

    def sample(contract: Contract, count: int) -> list[tuple[Any, Any]]:
        return [(i, i) for i in range(count)]

    acquire = CertifiedAcquirer(no_fit, sample, train=80, tolerance=0.05, confidence=0.05,
                                screen=make_screen(), history=log)
    with authority():
        for _ in range(2):
            assert acquire(Contract(("a",), "b")) is None
        assert acquire.cache_hits == 0 and acquire.decisions == 2
        assert acquire.labels == 160
    log.memory.close()


def test_interrupted_sample_consumes_its_reservation_before_restart(tmp_path: Path) -> None:
    path = tmp_path / "history.sqlite"
    log = history(path)

    def crash(contract: Contract, count: int) -> list[tuple[Any, Any]]:
        raise RuntimeError("interrupted sample")

    acquire = CertifiedAcquirer(no_fit, crash, train=80, tolerance=0.05, confidence=0.05,
                                screen=make_screen(), history=log)
    with authority():
        with pytest.raises(RuntimeError, match="interrupted sample"):
            acquire(Contract(("a",), "b"))
        log.memory.close()
        resumed = acquirer(history(path))
        assert resumed.history is not None and resumed.screen is not None
        resumed(Contract(("a",), "b"))
        assert resumed.screen.last is not None
        assert resumed.screen.last.level == resumed.screen.confidence / 6
        resumed.history.memory.close()


def test_bounded_index_misses_can_only_trigger_new_reserved_tests(tmp_path: Path) -> None:
    log = history(tmp_path / "history.sqlite", entries=1)
    acquire = acquirer(log)
    with authority():
        for output in ("b", "c", "b", "c"):
            acquire(Contract(("a",), output))
        assert acquire.labels == 192 and acquire.decisions == 3
        assert acquire.cache_hits == 1
        assert acquire.screen is not None and acquire.screen.last is not None
        assert acquire.screen.last.level == acquire.screen.confidence / 30
    log.memory.close()


def test_atomic_position_api_preserves_duplicates_and_never_reuses_evicted_positions(
        tmp_path: Path) -> None:
    memory = store(tmp_path / "history.sqlite")
    with authority():
        record = MemoryRecord("record", b"x", "host", 0.0)
        position, reference = memory.append_position(record)
        assert memory.append_position(record) == (position, reference)
        memory.remove(reference)
        assert memory.append_position(record) == (position + 1, reference)
    memory.close()


def test_admission_spending_also_survives_restart_without_a_screen(tmp_path: Path) -> None:
    path = tmp_path / "history.sqlite"
    cursor = 0

    def sample(contract: Contract, count: int) -> list[tuple[Any, Any]]:
        nonlocal cursor
        rows = [(float(i), 3.0 * i + 7) for i in range(cursor, cursor + count)]
        cursor += count
        return rows

    with authority():
        for index in range(2):
            log = history(path)
            acquire = CertifiedAcquirer(partial(fit_affine, cost=1.0), sample, train=8,
                                        tolerance=0.05, confidence=0.05, history=log,
                                        agree=lambda a, b: abs(a - b) < 0.5)
            assert acquire(Contract(("a",), "b")) is not None
            assert acquire.labels == 8 + required_cases(0.05, decision_level(0.05, index))
            log.memory.close()


def test_history_consumes_skipped_positions_without_materializing_records(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    log = history(tmp_path / "history", entries=2)
    with authority():
        log.memory.append(MemoryRecord("record", b"unrelated", "other", 0))
        log.memory.append(MemoryRecord("other", b"unrelated", "host", 0))
        log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 0))
        with monkeypatch.context() as patch:
            patch.setattr(type(log.memory), "replay", lambda *a, **kw: pytest.fail("full record replay"))
            assert not log.refused(b"a")
            assert log.refused(b"a")


def test_native_history_decodes_the_last_member_and_empty_keys(tmp_path: Path) -> None:
    log = history(tmp_path / "history")
    payloads = (
        b'{"kind":"refusal","kind":"attempt","key":"01"}',
        b'{"kind":"attempt","kind":"refusal","key":"02","k\\u0065y":"00ff"}',
        b'{"kind":"ref\\u0075sal","key":""}',
        b'{"kind":null}',
    )
    with authority():
        refs = [log.memory.append(MemoryRecord("record", data, "host", 0)) for data in payloads]
        assert not log.refused(b"missing")
        assert list(log.refusals.items()) == [(b"\x00\xff", refs[1]), (b"", refs[2])]
        assert log.position == len(payloads)


@pytest.mark.parametrize("bad", [
    b"{", b'{"kind":"refusal"}', b'{"kind":"refusal","key":5}', b'{"kind":"refusal","key":"a"}',
    b'{"kind":"refusal","key":"gg"}', b'{"kind":"refusal","key":"AB"}', b"[]", b'{"kind":"\xff"}',
    '{"kind":"refusal","key":"61"}'.encode("utf-16"),
])
@pytest.mark.parametrize("batched", [False, True])
def test_history_errors_preserve_partial_progress(tmp_path: Path, bad: bytes, batched: bool) -> None:
    log = history(tmp_path / "history")
    with authority():
        first = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 0))
        log.memory.append(MemoryRecord("record", bad, "host", 0))
        log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"62"}', "host", 0))
        def refused() -> bool:
            return log.refused_many((b"b",))[0] if batched else log.refused(b"b")

        with pytest.raises(ValueError, match="not written as its writers write"):
            refused()
        assert log.position == 2
        assert list(log.refusals.items()) == [(b"a", first)]
        assert refused()


def test_history_entries_may_hold_any_text(tmp_path: Path) -> None:
    log = history(tmp_path / "history")
    with authority():
        log.memory.append(MemoryRecord("record", '{"by":"Åse","kind":"refusal","key":"abcd"}'.encode(), "host", 0))
        assert log.refused(bytes.fromhex("abcd"))


def test_history_writes_its_entries_as_canonical_json(tmp_path: Path) -> None:
    log = history(tmp_path / "history")
    level = Fraction(0.05) / (10**6 * (10**6 + 1))
    with authority():
        for pairs in (((0, 1),), ((0, 1), (2, 10), (11, 63)), tuple((2 * i, 2 * i + 1) for i in range(32))):
            index, ticket = log.reserve(b"\x00\xffkey")
            attempt = log.memory.get(ticket)
            entry = json.loads(attempt.payload)
            assert attempt == MemoryRecord("record", canonical(entry), "host", 0.0)
            assert entry == {"kind": "attempt", "key": b"\x00\xffkey".hex(), "nonce": entry["nonce"]}
            assert len(bytes.fromhex(entry["nonce"])) == 16
            reference = log.remember(b"\x00\xffkey", ticket, ScreenResult(64, pairs, 1, level))
            assert log.memory.get(reference) == MemoryRecord("record", canonical({
                "kind": "refusal", "key": b"\x00\xffkey".hex(), "cases": 64, "pairs": pairs, "threshold": 1,
                "level": str(level)}), "host", 0.0, parents=(ticket,))
            assert log.refusals == {b"\x00\xffkey": reference}
        assert log.reserve(b"")[0] == index + 2
        with pytest.raises(ValueError):
            log.remember(b"a", ticket, ScreenResult(4, ((0, 1),), 2, level))
        with pytest.raises(StoreConflict):
            log.remember(b"a", ticket, ScreenResult(4, ((0, 4),), 1, level))
        with pytest.raises(ValueError, match="parent"):
            log.remember(b"a", "sha256:" + "0" * 64, ScreenResult(4, ((0, 1),), 1, level))
        assert list(log.refusals) == [b"\x00\xffkey"]


def test_warm_refusal_validates_without_loading_a_record(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    log = history(tmp_path / "history")
    with authority():
        first = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 0))
        assert log.refused(b"a")
        with monkeypatch.context() as patch:
            patch.setattr(log.memory, "get", lambda *_: pytest.fail("materialized a cached record"))
            assert log.refused(b"a")
            log.memory.remove(first)
            assert not log.refused(b"a")
            assert b"a" not in log.refusals


@pytest.mark.parametrize("keys", [(b"a",), (b"a", b"b")])
def test_a_known_refusal_with_a_damaged_record_does_not_stand(tmp_path: Path, keys: tuple[bytes, ...]) -> None:
    log = history(tmp_path / "history")
    records = log.memory.store
    with authority():
        log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 0))
        assert log.refused(b"a")
        records.update(records.inspect(), 20, [dict(channel=1, address=1, bytes=b"{}")])
        for _ in range(2):
            with pytest.raises(ValueError, match="damaged"):
                log.refused_many(keys)


def test_new_refusal_replaces_evicted_hit_before_the_index_is_checked(tmp_path: Path) -> None:
    log = history(tmp_path / "history")
    with authority():
        first = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 0))
        assert log.refused(b"a")
        log.memory.remove(first)
        second = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 1))
        assert log.refused(b"a")
        assert log.refusals[b"a"] == second


def test_refusal_batch_checks_eviction_and_refreshes_before_reusing_a_key(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    log = history(tmp_path / "history")
    with authority():
        first = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 0))
        second = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"62"}', "host", 0))
        assert log.refused_many((b"a", b"b")) == (True, True)
        with monkeypatch.context() as patch:
            patch.setattr(log.memory, "get", lambda *_: pytest.fail("materialized a cached record"))
            assert log.refused_many((b"b", b"b", b"missing", b"a")) == (True, True, False, True)
            assert list(log.refusals) == [b"b", b"a"]
            log.memory.remove(first)
            assert log.refused_many((b"a", b"b", b"a")) == (False, True, False)
            assert list(log.refusals.items()) == [(b"b", second)]
        replacement = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 1))
        with monkeypatch.context() as patch:
            patch.setattr(log.memory, "get", lambda *_: pytest.fail("materialized a refreshed record"))
            assert log.refused_many((b"a", b"missing", b"b")) == (True, False, True)
        assert list(log.refusals.items()) == [(b"a", replacement), (b"b", second)]
    with pytest.raises(EffectDenied):
        log.refused_many((b"a", b"b"))


def test_refusal_batch_reads_a_page_for_each_key_when_history_is_behind(tmp_path: Path) -> None:
    log = history(tmp_path / "history", entries=1)
    with authority():
        log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"61"}', "host", 0))
        log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"62"}', "host", 1))
        last = log.memory.append(MemoryRecord("record", b'{"kind":"refusal","key":"63"}', "host", 2))
        assert log.refused_many((b"b",)) == (False,)
        assert log.position == 1
        assert log.refused_many((b"c", b"a", b"b")) == (True, False, False)
        assert list(log.refusals.items()) == [(b"c", last)]
        assert log.position == 3


@pytest.mark.parametrize("seed", range(30))
def test_the_refusal_used_longest_ago_is_forgotten_first(tmp_path: Path, seed: int) -> None:
    draw = random.Random(seed)
    entries, names = draw.choice([1, 3, 10]), [b"", b"a", b"ab", b"b", b"c"]
    log = history(tmp_path / "history", entries=entries)
    stored: OrderedDict[str, bytes] = OrderedDict()
    unread: list[str] = []
    known: OrderedDict[bytes, str] = OrderedDict()

    def note(reference: str) -> None:
        known[stored[reference]] = reference
        known.move_to_end(stored[reference])
        if len(known) > entries:
            known.popitem(last=False)

    with authority():
        for step in range(60):
            choice = draw.random()
            if choice < 0.35:
                key = draw.choice(names)
                body = b'{"kind":"refusal","key":"%s"}' % key.hex().encode()
                reference = log.memory.append(MemoryRecord("record", body, "host", step))
                stored[reference] = key
                unread.append(reference)
            elif choice < 0.5 and stored:
                gone = draw.choice(list(stored))
                log.memory.remove(gone)
                del stored[gone]
                unread = [reference for reference in unread if reference != gone]
            else:
                keys = draw.choices(names, k=draw.randrange(1, 4))
                # Each key pays for one page, and all are answered after the last.
                page, unread = unread[:entries * len(keys)], unread[entries * len(keys):]
                for reference in page:
                    note(reference)
                expected = tuple(known.get(key) in stored for key in keys)
                assert log.refused_many(keys) == expected
                for key, stands in zip(keys, expected, strict=True):
                    if stands:
                        known.move_to_end(key)
                    else:
                        known.pop(key, None)
            assert list(log.refusals.items()) == list(known.items())
