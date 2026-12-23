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

from array import array
from collections.abc import Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from itertools import accumulate, chain
from operator import itemgetter
from typing import Protocol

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
        stored.extend(map(itemgetter(1), rows))
        after = rows[-1][0]
    return list(required("gating").eviction_candidates(drawn, stored, tuple(guard)))


def evict(memory: MemoryBackend, requested: Sequence[Ref], *,
          catalog: RouteCatalog | None = None, sampler: RecordSampler | None = None,
          forced: bool = False, needed: int | None = None,
          pending: Collection[Ref] = ()) -> Eviction:
    """Remove ``requested`` records in order, stopping once ``needed`` bytes are
    freed if given. Without ``forced``, protected and pending records are kept.
    Each removal lasts and is withdrawn even when a later one fails."""
    # Validate evidence even for forced removal. The forced policy never
    # consults a guard, so it need not materialize the unused sampler pools.
    evidence = catalog.record_evidence if forced and catalog is not None else ()
    guard: frozenset[Ref] = frozenset() if forced else protected(catalog, sampler, pending)
    routes, records = tuple(zip(*evidence, strict=True)) or ((), ())
    offered = tuple(requested)
    freed = array("Q", bytes(8 * len(offered)))
    withdrawn: dict[str, int] = {}

    def withdraw(gone: tuple[Ref, ...]) -> None:
        if sampler is not None:
            withdrawn.update(sampler.withdraw_records(frozenset(gone)))

    done = required("gating").evict(
        (memory.evict_into, withdraw, freed), freed, offered, tuple(guard),
        array("q", accumulate(map(len, records))), tuple(chain.from_iterable(records)), forced,
        -1 if needed is None else min(max(needed, 0), (1 << 63) - 1))
    return Eviction(tuple(map(offered.__getitem__, done["removed"])), done["freed"],
                    tuple(map(offered.__getitem__, done["kept"])), withdrawn,
                    tuple(dict.fromkeys(map(routes.__getitem__, done["unprotected"]))))
