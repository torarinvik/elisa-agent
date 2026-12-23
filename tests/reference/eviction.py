"""Eviction as Python did it before Elisa: one record after another."""

from __future__ import annotations

from collections.abc import Collection, Sequence

from nca.memory import MemoryBackend
from nca.objects import Ref
from nca.retention.eviction import Eviction, RecordSampler, protected
from nca.retention.routes import RouteCatalog


def candidates(memory: MemoryBackend, guard: frozenset[Ref], sampler: RecordSampler | None = None, *,
               page: int = 1024) -> list[Ref]:
    drawn = [] if sampler is None else list(sampler.record_refs(drawn=True))
    order = dict.fromkeys(ref for ref in drawn if ref not in guard)
    after = 0
    while rows := memory.scan(after=after, limit=page):
        order.update((ref, None) for _, ref in rows if ref not in guard)
        after = rows[-1][0]
    return list(order)


def evict(memory: MemoryBackend, requested: Sequence[Ref], *, catalog: RouteCatalog | None = None,
          sampler: RecordSampler | None = None, forced: bool = False, needed: int | None = None,
          pending: Collection[Ref] = ()) -> Eviction:
    evidence = catalog.record_evidence if forced and catalog is not None else ()
    guard: frozenset[Ref] = frozenset() if forced else protected(catalog, sampler, pending)
    removed: list[Ref] = []
    kept: list[Ref] = []
    freed = 0
    try:
        for reference in dict.fromkeys(requested):
            if needed is not None and freed >= needed:
                break
            if reference in guard:
                kept.append(reference)
                continue
            try:
                freed += memory.remove(reference)
            except ValueError:
                kept.append(reference)
                continue
            removed.append(reference)
    finally:
        gone = frozenset(removed)
        withdrawn = sampler.withdraw_records(gone) if sampler is not None and gone else {}
    return Eviction(tuple(removed), freed, tuple(kept), withdrawn, tuple(dict.fromkeys(
        identity for identity, records in evidence if not gone.isdisjoint(records))))
