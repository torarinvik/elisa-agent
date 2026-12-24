"""Evidence-preserving eviction and record removal (§43.11)."""

import random
from collections.abc import Iterator
from dataclasses import replace
from pathlib import Path

import pytest

from nca.effects import effect_scope, expert_scope
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryBackend, MemoryRecord, record_store
from nca.objects import Attestation
from nca.planner import Apply, Given
from nca.retention.eviction import candidates, evict, protected
from nca.retention.routes import ProtectedRoute, RouteCatalog
from nca.retention.sampled import SampledGate
from reference import eviction as earlier
from test_consolidation import Incumbent, correct, decode

Memory = tuple[MemoryBackend, tuple[str, ...]]
SCOPE = frozenset({"read", "write"})


def open_store(path: Path, capacity: int = 100000) -> MemoryBackend:
    return record_store(path, capacity_bytes=capacity, read_effect="read", write_effect="write")


@pytest.fixture
def memory(tmp_path: Path) -> Iterator[Memory]:
    store = open_store(tmp_path / "memory.sqlite")
    try:
        with effect_scope(SCOPE), expert_scope(SCOPE):
            yield store, tuple(store.append(MemoryRecord("case", str(k).encode(), "src", k))
                               for k in range(40))
    finally:
        store.close()


def test_remove_frees_capacity_and_keeps_positions_increasing(memory: Memory) -> None:
    store, refs = memory
    used, count = store.usage()
    freed = store.remove(refs[-1])
    assert store.usage() == (used - freed, count - 1)
    with pytest.raises(KeyError):
        store.get(refs[-1])
    with pytest.raises(KeyError):
        store.remove(refs[-1])
    fresh = store.append(MemoryRecord("case", b"new", "src", 99.0))
    positions = [position for position, _ in store.scan(limit=100)]
    assert positions == sorted(set(positions))
    assert store.scan(limit=100)[-1][1] == fresh


def test_parents_cannot_be_removed_while_children_remain(memory: Memory) -> None:
    store, refs = memory
    child = store.append(MemoryRecord("case", b"child", "src", 50.0, parents=(refs[0],)))
    with pytest.raises(ValueError, match="parent"):
        store.remove(refs[0])
    store.remove(child)
    store.remove(refs[0])


def test_native_eviction_preserves_order_and_stops_at_target(
        memory: Memory, monkeypatch: pytest.MonkeyPatch) -> None:
    store, refs = memory
    child = MemoryRecord("case", b"child", "src", 50, parents=(refs[0],))
    child_ref = store.append(child)
    before = store.usage()
    monkeypatch.setattr(store, "remove", lambda ref: pytest.fail("per-record host removal"))
    charge = len(child.encode()) + len(child_ref)
    result = evict(store, [refs[0], refs[1], child_ref, child_ref, refs[0], "absent"],
                   pending=[refs[1]], needed=charge)
    assert result.removed == (child_ref,)
    assert result.kept == (refs[0], refs[1])
    assert result.freed == charge
    assert store.usage() == (before[0] - charge, before[1] - 1)
    assert evict(store, [refs[0], refs[1]], needed=0).kept == ()
    assert evict(store, [refs[0]], forced=True, pending=refs).removed == (refs[0],)


def test_native_eviction_missing_reference_preserves_committed_prefix(memory: Memory) -> None:
    store, refs = memory
    with pytest.raises(KeyError) as error:
        evict(store, [refs[0], "absent", refs[1]])
    assert error.value.args == ("absent",)
    assert store.usage()[1] == len(refs) - 1
    assert store.get(refs[1]).ref == refs[1]


def test_native_eviction_carries_remaining_target_across_pages(memory: Memory) -> None:
    store, refs = memory
    pending = tuple(f"protected-{i}" for i in range(127))
    requested = (*pending, *refs)
    first = store.get(refs[0])
    charge = len(first.encode()) + len(first.ref)
    result = evict(store, requested, pending=pending, needed=charge + 1)
    assert result.kept == pending
    assert result.removed == refs[:2]
    assert store.usage()[1] == len(refs) - 2


def catalog_and_gate(refs: tuple[str, ...]) -> tuple[RouteCatalog, tuple[Attestation, ...]]:
    claims = (evaluation("root", benchmark(refs[:20]), [True] * len(refs[:20]), "lab", records=refs[:20]),)
    route = ProtectedRoute("root", ("key",), Apply(Incumbent(), (Given("key", 0),)), decode,
                           correct)
    return RouteCatalog((route,), claims), claims


def test_malformed_evidence_fails_before_forced_removal(memory: Memory) -> None:
    store, refs = memory
    catalog, claims = catalog_and_gate(refs)
    invalid = replace(claims[0], claim={**claims[0].claim, "records": [refs[0], 4]})
    damaged = RouteCatalog(tuple(catalog.routes.values()), (invalid,))
    before = store.usage()
    with pytest.raises(ValueError, match="references"):
        evict(store, refs, catalog=damaged, forced=True)
    assert store.usage() == before


def test_ordinary_eviction_never_removes_protected_records(memory: Memory) -> None:
    """``NCA.evict_keeps_protected``."""
    store, refs = memory
    catalog, claims = catalog_and_gate(refs)
    gate = SampledGate(store, claims, {"lab"}, tolerance=0.5, confidence=0.5, seed=2,
                       max_cases=100)
    guard = protected(catalog, gate)
    assert guard == frozenset(refs[:20])
    result = evict(store, refs, catalog=catalog, sampler=gate)
    assert set(result.kept) == set(refs[:20]) and set(result.removed) == set(refs[20:])
    assert all(store.get(ref) for ref in refs[:20])
    assert result.withdrawn == {} and result.unprotected == ()


def test_candidates_prefer_drawn_cases_then_append_order(memory: Memory) -> None:
    store, refs = memory
    claims = (evaluation("root", benchmark(refs[:20]), [True] * 20, "lab", records=refs[:20]),)
    gate = SampledGate(store, claims, {"lab"}, tolerance=0.5, confidence=0.5, seed=2,
                       max_cases=100)
    decision = gate.decide(["root"], lambda identity, record, baseline: False)
    drawn = decision.routes[0].records
    order = candidates(store, protected(sampler=gate), gate)
    assert order[:len(drawn)] == list(drawn)
    assert order[len(drawn):] == list(refs[20:])
    result = evict(store, order, sampler=gate, needed=1)
    assert len(result.removed) == 1 and result.removed[0] == drawn[0]


def test_inherited_catalog_reuses_immutable_protection(memory: Memory) -> None:
    store, refs = memory
    catalog, _ = catalog_and_gate(refs)
    original = protected(catalog)
    inherited = catalog.replan({"root": Apply(Incumbent(), (Given("key", 0),))}, store, {"lab"}, max_cases=20,
                               budget=1, max_losses=20).catalog
    assert inherited is not catalog
    exposed = catalog.retained[0].claim.get("records")
    assert isinstance(exposed, list)
    exposed.clear()
    assert protected(inherited) is original
    assert original == frozenset(refs[:20])
    assert inherited.record_evidence == (("root", refs[:20]),)


def test_native_budget_error_withdraws_committed_prefix(tmp_path: Path) -> None:
    from nca.memory import IndexedStore

    store = IndexedStore(tmp_path / "memory")
    store.create_channels(1, 1, capacity_bytes=5000)
    channel = store.records(read_effect="read", write_effect="write")
    limited = store.records(read_effect="read", write_effect="write", payload_bytes=512)
    with expert_scope(SCOPE):
        large = channel.append(MemoryRecord("item", bytes(1024), "source", 0))
        small = channel.append(MemoryRecord("item", b"x", "source", 1))
        refs = (small, large)
        claim = evaluation("root", benchmark(refs), [True, True], "lab", records=refs)
        gate = SampledGate(limited, (claim,), {"lab"}, tolerance=0.5, confidence=0.5, seed=2,
                           max_cases=100)
        with pytest.raises(BufferError):
            evict(limited, refs, sampler=gate, forced=True)
        assert gate.unused("root") == {large}
        assert channel.scan(limit=2) == ((1, large),)


def test_forced_failure_withdraws_only_committed_removals(memory: Memory) -> None:
    store, refs = memory
    catalog, claims = catalog_and_gate(refs)
    gate = SampledGate(store, claims, {"lab"}, tolerance=0.5, confidence=0.5, seed=2,
                       max_cases=100)
    with pytest.raises(KeyError, match="absent"):
        evict(store, [refs[0], "absent", refs[1]], catalog=catalog, sampler=gate, forced=True)
    assert gate.unused("root") == frozenset(refs[1:20])
    assert store.get(refs[1]).ref == refs[1]
    with pytest.raises(KeyError):
        store.get(refs[0])


def test_forced_removal_withdraws_evidence_and_reports_it(memory: Memory) -> None:
    """``NCA.withdraw_fresh``: later draws use only remaining unused cases."""
    store, refs = memory
    catalog, claims = catalog_and_gate(refs)
    gate = SampledGate(store, claims, {"lab"}, tolerance=0.5, confidence=0.5, seed=2,
                       max_cases=100)
    first = gate.decide(["root"], lambda identity, record, baseline: False)
    drawn = set(first.routes[0].records)
    before = gate.remaining("root")
    victims = [ref for ref in refs[:20] if ref not in drawn][:3]
    result = evict(store, victims, catalog=catalog, sampler=gate, forced=True)
    assert set(result.removed) == set(victims)
    assert result.withdrawn == {"root": 3} and result.unprotected == ("root",)
    assert gate.remaining("root") == before - 3
    later = gate.decide(["root"], lambda identity, record, baseline: False)
    assert set(later.routes[0].records).isdisjoint(drawn | set(victims))


def test_evicted_drawn_cases_leave_the_pool_and_pending_records_are_kept(
        memory: Memory) -> None:
    store, refs = memory
    claims = (evaluation("root", benchmark(refs[:20]), [True] * 20, "lab", records=refs[:20]),)
    gate = SampledGate(store, claims, {"lab"}, tolerance=0.5, confidence=0.5, seed=2,
                       max_cases=100)
    drawn = gate.decide(["root"], lambda identity, record, baseline: False).routes[0].records
    result = evict(store, list(drawn), sampler=gate)
    assert set(result.removed) == set(drawn) and result.withdrawn == {}
    assert gate.drawn("root") == ()
    assert candidates(store, protected(sampler=gate), gate)[0] == refs[20]
    kept = evict(store, refs[20:25], sampler=gate, pending=refs[20:25])
    assert kept.removed == () and set(kept.kept) == set(refs[20:25])


class Pool:
    """Evidence of one route, some of it drawn, that notes what is withdrawn."""

    def __init__(self, drawn: list[str], unused: list[str]) -> None:
        self.pools = {True: drawn, False: unused}
        self.gone: list[frozenset[str]] = []

    def record_refs(self, *, drawn: bool) -> list[str]:
        return self.pools[drawn]

    def withdraw_records(self, references: frozenset[str]) -> dict[str, int]:
        self.gone.append(references)
        lost = len(references.intersection(self.pools[False]))
        return {"route": lost} if lost else {}


@pytest.mark.parametrize("seed", range(40))
def test_eviction_does_what_the_earlier_version_did(tmp_path: Path, seed: int) -> None:
    chance = random.Random(seed)
    with effect_scope(SCOPE), expert_scope(SCOPE):
        stores, answers = [open_store(tmp_path / name) for name in ("one", "other")], []
        refs: list[str] = []
        for place in range(12):
            parents = tuple(chance.sample(refs, 1)) if refs and chance.random() < 0.3 else ()
            record = MemoryRecord("case", bytes(chance.randrange(40)), "src", place, parents=parents)
            refs.append([store.append(record) for store in stores][0])
        drawn, unused, pending = (chance.sample(refs, chance.randrange(5)) for _ in range(3))
        wanted = chance.choices([*refs, "absent"] if chance.random() < 0.3 else refs, k=chance.randrange(16))
        needed = chance.choice([None, -3, 0, 1, 300, 900])
        catalog = catalog_and_gate(tuple(refs[3:]))[0] if chance.random() < 0.5 else None
        for store, module in zip(stores, (earlier, None), strict=True):
            pool = Pool(drawn, unused)
            remove, order = (evict, candidates) if module is None else (module.evict, module.candidates)
            told: list[object] = [order(store, protected(sampler=pool, pending=pending), pool, page=5)]
            try:
                done = remove(store, wanted, catalog=catalog, sampler=pool, forced=seed % 2 == 0, needed=needed, pending=pending)
                told.append((done.removed, done.freed, done.kept, dict(done.withdrawn), done.unprotected))
            except KeyError as error:
                told.append(error.args)
            answers.append((told, pool.gone, store.usage(), store.scan(limit=100)))
            store.close()
    assert answers[0] == answers[1]
