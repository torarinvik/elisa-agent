"""Evidence-preserving eviction of episodic records (§43.11).

Memory is bounded, so records must eventually be removed. A record is
*protected* while a gate may still rely on it: it is named by a retained
evaluation of a route catalog (exact replay scores every such record), or it is
a case a sampled gate has not drawn yet. Ordinary eviction never removes a
protected record (``NCA.evict_keeps_protected``). The preferred candidates are
cases sampled gates have already drawn, which no decision will use again,
then unprotected records oldest first. A forced removal, such as a deletion
request, removes protected records too, but withdraws them from the sampler
and reports the routes whose evidence shrank: their gates then refuse for
insufficient or missing evidence rather than accept without it
(``NCA.withdraw_fresh``). Records that other records name as parents are kept.
"""

from __future__ import annotations

from collections.abc import Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Protocol, runtime_checkable

from nca.memory import MemoryBackend
from nca.native import required
from nca.objects import Ref
from nca.retention.routes import RouteCatalog


class RecordSampler(Protocol):
    """Evidence held by a sampler, addressed by durable record reference."""

    def record_refs(self, *, drawn: bool) -> Iterable[Ref]: ...

    def withdraw_records(self, references: frozenset[Ref]) -> dict[str, int]: ...


@dataclass(frozen=True)
class Eviction:
    removed: tuple[Ref, ...]
    freed: int
    """Logical bytes released."""
    kept: tuple[Ref, ...]
    """Candidates left in place: protected (unless forced) or parents."""
    withdrawn: Mapping[str, int] = field(default_factory=dict)
    """Forced only: unused sampled cases each route lost."""
    unprotected: tuple[str, ...] = ()
    """Forced only: catalog anchors whose retained evaluations name a removed
    record; exact replay of those routes now fails rather than accepts."""


def protected(catalog: RouteCatalog | None = None, sampler: RecordSampler | None = None,
              pending: Collection[Ref] = ()) -> frozenset[Ref]:
    """Records a gate may still rely on, plus ``pending`` records the caller
    has stored but not yet handed to a gate."""
    retained = catalog.protected_records if catalog is not None else frozenset()
    if sampler is None and not pending:
        return retained
    found = set(retained)
    found.update(pending)
    if sampler is not None:
        found.update(sampler.record_refs(drawn=False))
    return frozenset(found)


def candidates(memory: MemoryBackend, guard: frozenset[Ref],
               sampler: RecordSampler | None = None, *, page: int = 1024) -> list[Ref]:
    """Eviction order: drawn sampled cases first, then other unprotected
    records in append order."""
    drawn = [] if sampler is None else list(sampler.record_refs(drawn=True))
    stored: list[Ref] = []
    after = 0
    while rows := memory.scan(after=after, limit=page):
        stored.extend(ref for _, ref in rows)
        after = rows[-1][0]
    offered = drawn + stored
    return [offered[place] for place in required("gating").eviction_order(drawn, stored, tuple(guard))]


@runtime_checkable
class _OrderedEviction(Protocol):
    """Optional storage capability for a deduplicated candidate sequence."""

    def evict_ordered_into(self, references: Sequence[Ref], guard: frozenset[Ref], removed: list[Ref], *,
                           forced: bool, needed: int | None) -> tuple[int, tuple[Ref, ...]]: ...


def _remove(memory: MemoryBackend, requested: Sequence[Ref], guard: frozenset[Ref], removed: list[Ref],
            forced: bool, needed: int | None) -> tuple[int, tuple[Ref, ...]]:
    if isinstance(memory, _OrderedEviction):
        return memory.evict_ordered_into(requested, guard, removed, forced=forced, needed=needed)
    kept, freed = [], 0
    for reference in requested:
        if needed is not None and freed >= needed:
            break
        if reference in guard and not forced:
            kept.append(reference)
            continue
        try:
            freed += memory.remove(reference)
        except ValueError:
            kept.append(reference)
            continue
        removed.append(reference)
    return freed, tuple(kept)


def evict(memory: MemoryBackend, requested: Sequence[Ref], *,
          catalog: RouteCatalog | None = None, sampler: RecordSampler | None = None,
          forced: bool = False, needed: int | None = None,
          pending: Collection[Ref] = ()) -> Eviction:
    """Remove ``requested`` records in order, stopping once ``needed`` bytes are
    freed if given. Without ``forced``, protected and pending records are kept."""
    # Validate evidence even for forced removal. The forced policy never
    # consults a guard, so it need not materialize the unused sampler pools.
    evidence = catalog.record_evidence if forced and catalog is not None else ()
    guard: frozenset[Ref] = frozenset() if forced else protected(catalog, sampler, pending)
    removed: list[Ref] = []
    unprotected: tuple[str, ...] = ()
    try:
        freed, kept = _remove(memory, tuple(dict.fromkeys(requested)), guard, removed, forced, needed)
    finally:
        # Each successful deletion is durable even when a later request fails.
        gone = frozenset(removed)
        withdrawn = sampler.withdraw_records(gone) if sampler is not None and gone else {}
    if forced and gone:
        unprotected = tuple(dict.fromkeys(
            identity for identity, records in evidence if not gone.isdisjoint(records)))
    return Eviction(tuple(removed), freed, kept, withdrawn, unprotected)
