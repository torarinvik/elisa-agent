"""Deciding proposals over a ``NativeReplay``'s retained cases by sampled admission in Elisa (§43.7).

``NativeSampledGate`` decides as ``SampledGate`` does: each decision reads only the fresh cases it draws, however
many are retained.
"""
from __future__ import annotations

import random
import sys
from array import array
from collections import defaultdict
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from itertools import accumulate

from nca import native
from nca.evidence import Issuers
from nca.memory import MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref
from nca.retention.native import NativeReplay

# A sampled decision's index, cases, acceptance and calls.
_VERDICT_COLUMNS = 4


@dataclass(frozen=True)
class SampledVerdict:
    """A sampled decision: its place in the risk budget, or ``None`` if it drew nothing; the cases drawn from each
    changed route; each such route's losses; the routes too short to draw from; and the expert and judge calls."""

    index: int | None
    cases: int
    losses: tuple[tuple[int, int], ...]
    insufficient: tuple[int, ...]
    calls: int

    @property
    def accepted(self) -> bool:
        return not self.insufficient and all(lost == 0 for _, lost in self.losses)


class NativeSampledGate:
    """Sampled admission over the retained cases of a ``NativeReplay`` (§43.7, Theorem 43.1), decided in Elisa.

    Each route's pool holds its cases in draw order: every batch ``add`` gives a route is shuffled with ``seed`` and
    placed behind its unused cases. A decision draws as many unused cases from every route a proposal changes as the
    decision's share of ``confidence`` needs, consumes them before they are answered, and accepts only if the
    candidates answer rightly every drawn case the retained baseline got right. If each pool is an i.i.d. sample of
    its route's operating distribution, the chance that any decision ever admits a candidate whose loss rate on a
    changed route exceeds ``tolerance`` is at most ``confidence`` (``NCA.sampledGate_sound``).
    """

    def __init__(self, replay: NativeReplay, *, tolerance: float, confidence: float, seed: int) -> None:
        if not (0 < tolerance < 1 and 0 < confidence < 1):
            raise ValueError("tolerance and confidence must lie in (0, 1)")
        module = native.load("episodes")
        entries = ("seed_shuffle", "seed_shuffle_words", "sample", "pool_cases", "pool_suffix", "withdraw_cases")
        if module is None or not all(hasattr(module, name) for name in entries):
            raise RuntimeError(f"native sampled admission requires episodes with {', '.join(entries)}")
        self._sample = module.sample
        self._pool_cases = module.pool_cases
        self._pool_suffix = module.pool_suffix
        self._withdraw_cases = module.withdraw_cases
        self._episode_error = module.EpisodeError
        self.replay, self.tolerance, self.confidence = replay, tolerance, confidence
        self._sampling = dict(capacity=replay.capacity, confidence=replay.confidence, tolerance=tolerance,
                              risk=confidence)
        if type(seed) is int:
            magnitude = abs(seed)
            bits = magnitude.bit_length()
            self._state = array("I", [0]) * 625
            if bits <= 64:
                seeded = module.seed_shuffle(magnitude, self._state)
            else:
                key = array("I", magnitude.to_bytes(4 * ((bits + 31) // 32), "little"))
                if sys.byteorder != "little":
                    key.byteswap()
                seeded = module.seed_shuffle_words(key, self._state)
            if not seeded:
                raise RuntimeError("invalid shuffle state layout")
        else:
            # Preserve Python's other seed formats, including integer subclasses.
            self._state = array("I", random.Random(seed).getstate()[1])
        self._pools: list[array[int]] = []
        self._known: set[int] = set()
        self._membership = bytearray()
        self._records: dict[int, Ref] = {}
        # A single case already identifies its route in replay. Only shared
        # evidence needs a route-to-case map.
        self._by_record: dict[Ref, int | dict[int, int]] = {}
        self._positions = array("q", [0])
        self._pool_record: dict[str, array[int]] = {}
        self._stale = False

    @property
    def decisions(self) -> int:
        """How many decisions have drawn cases."""
        return self._positions[-1]

    def _batch(self, route: int, cases: Sequence[int]) -> array[int]:
        if type(route) is not int or not 0 <= route < len(self.replay):
            raise IndexError("no route has this index")
        # Copy caller indices before compacting. The native entry validates
        # the entire batch before marking any of the gate's membership bits.
        if type(cases) is array and cases.typecode == "q":
            batch = cases[:]
        else:
            indices = tuple(cases)
            if not all(type(index) is int for index in indices):
                raise ValueError("a pooled case is a retained case of its route")
            try:
                batch = array("q", indices)
            except OverflowError as error:
                raise ValueError("a pooled case is a retained case of its route") from error
        self._ensure_membership()
        return batch

    def _ensure_membership(self) -> None:
        self._grow()
        missing = (self.replay.cases + 7) // 8 - len(self._membership)
        if missing > 0:
            self._membership.extend(bytes(missing))

    def add(self, route: int, cases: Sequence[int]) -> None:
        """Shuffle retained cases of a route and place them behind its unused cases."""
        self._admit(route, self._batch(route, cases), self._pool_cases)

    def _admit(self, route: int, batch: array[int], pool: Callable[..., int]) -> None:
        try:
            count = pool(route, self.replay._owners, self._membership, batch, self._state)
        except self._episode_error as error:
            raise ValueError("a pooled case is a retained case of its route") from error
        del batch[count:]
        # Both admission paths supply private storage, even for caller arrays.
        if self._pools[route]:
            self._pools[route].extend(batch)
        elif count:
            self._pools[route] = batch
        self._known.add(route)
        self._stale |= bool(count)

    def withdraw(self, route: int, cases: Sequence[int]) -> int:
        """Remove cases from this gate and return the number of unused cases lost.

        A previously drawn index stays retired. An unused index may be added
        again explicitly. The underlying replay and its records are unchanged.
        """
        return self._withdraw(route, self._batch(route, cases), retire=False)

    def _withdraw(self, route: int, batch: array[int], *, retire: bool) -> int:
        pool = self._pools[route]
        before = len(pool) - self._positions[route]
        try:
            kept = self._withdraw_cases(route, self.replay._owners, self._membership, pool,
                                        self._positions, batch, retire)
        except self._episode_error as error:
            raise ValueError("a pooled case is a retained case of its route") from error
        if kept != len(pool):
            del pool[kept:]
            self._stale = True
        return before - (len(pool) - self._positions[route])

    def add_attested(self, memory: MemoryBackend, retained: Sequence[Attestation], issuers: Issuers,
                     routes: Mapping[str, int], case: Callable[[MemoryRecord], tuple[bytes, bytes]]) -> None:
        """Pool each trusted route/record once, even across aliases and retries."""
        prepared = self.replay._prepare_attested(memory, retained, issuers, routes, case, self._by_record)
        for route, batch in prepared.items():
            if not batch.references and route in self._known:
                continue
            start = self.replay.cases
            self.replay._retain_prepared(route, batch)
            # At 32 cases the saved lookups outweigh creating two new dictionaries.
            if not self._records and len(batch.references) >= 32:
                # Preparation guarantees distinct references. Invert the ordered
                # index once, sharing case numbers even beyond small integers.
                self._records = dict(enumerate(batch.references, start))
                self._by_record = dict(zip(self._records.values(), self._records, strict=True))
            else:
                for index, reference in enumerate(batch.references, start):
                    self._records[index] = reference
                    previous = self._by_record.get(reference)
                    if previous is None:
                        self._by_record[reference] = index
                    elif isinstance(previous, int):
                        self._by_record[reference] = {self.replay.owner(previous): previous, route: index}
                    else:
                        previous[route] = index
            self._ensure_membership()
            self._admit(route, array("q", [0]) * len(batch.references), self._pool_suffix)

    def record_refs(self, *, drawn: bool) -> Iterator[Ref]:
        """Yield only cases with durable provenance, in route and pool order."""
        for route, pool in enumerate(self._pools):
            cursor = self._positions[route]
            for index in (pool[:cursor] if drawn else pool[cursor:]):
                if (reference := self._records.get(index)) is not None:
                    yield reference

    def withdraw_records(self, references: frozenset[Ref]) -> dict[str, int]:
        """Permanently retire deleted evidence. Losses use decimal route indices."""
        batches: defaultdict[int, array[int]] = defaultdict(lambda: array("q"))
        routes = self.replay._owners
        for reference in references:
            owners = self._by_record.get(reference)
            if owners is None:
                continue
            if isinstance(owners, int):
                batches[routes[owners]].append(owners)
            else:
                for route, index in owners.items():
                    batches[route].append(index)
        if not batches:
            return {}
        # Replay may have grown since admission. Prepare shared storage once
        # and pass the private route batches directly to the native validator.
        self._ensure_membership()
        lost = {}
        for route, batch in batches.items():
            if count := self._withdraw(route, batch, retire=True):
                lost[str(route)] = count
        return lost

    def record(self, case: int) -> Ref | None:
        """The attested record a case was retained from, if ``add_attested`` retained it."""
        return self._records.get(case)

    def knows(self, route: int) -> bool:
        """Whether cases were ever added for a route."""
        return route in self._known

    def drawn(self, route: int) -> tuple[int, ...]:
        """A route's cases already drawn, in draw order; no decision will draw them again."""
        self._grow()
        return tuple(self._pools[route][:self._positions[route]])

    def unused(self, route: int) -> frozenset[int]:
        """A route's cases no decision has drawn yet; proposals must not be trained on them."""
        self._grow()
        return frozenset(self._pools[route][self._positions[route]:])

    def remaining(self, route: int) -> int:
        self._grow()
        return len(self._pools[route]) - self._positions[route]

    def encode(self, proposals: Sequence[Mapping[int, int]]) -> array[int]:
        """Proposals as ``decide_encoded`` reads them: a row for each, each route's candidate library or -1. A row
        stays valid until another route is added to the replay."""
        self._grow()
        return self.replay.encode(proposals)

    def decide(self, candidates: Mapping[int, int]) -> SampledVerdict:
        """Admit a proposal giving routes candidate versions, by library index, only if fresh cases show no loss.

        A refusal for too few unused cases draws nothing and spends no budget. Otherwise the drawn cases are
        consumed, and the decision counted, even if answering them fails.
        """
        row = self.encode([candidates])
        verdicts, losses = array("q", bytes(8 * _VERDICT_COLUMNS)), array("q", bytes(8 * len(row)))
        self.decide_encoded(row, verdicts, losses)
        index, cases, _, calls = verdicts
        lost = tuple((route, losses[route]) for route in candidates)
        return SampledVerdict(None if index < 0 else index, cases, () if index < 0 else lost,
                              tuple(route for route, count in lost if count < 0), calls)

    def decide_encoded(self, candidates: array[int], verdicts: array[int], losses: array[int], *,
                       commit: bool = True) -> int:
        """Decide encoded proposals in order in one crossing, the libraries opened once for all of them, and return
        the cases drawn.

        Each decision writes a row of ``verdicts``: its index, or -1 if it drew nothing; its cases; 1 if it was
        accepted, else 0; and its expert and judge calls. It writes a row of ``losses`` too, each changed route's
        losses, or -1 where its pool was short. Without ``commit`` the decisions are a trial: each sees the draws of
        those before it, and afterwards every case is unused and every decision uncounted again, so their verdicts
        admit nothing.
        """
        self._grow()
        if self._stale:
            # The native reader borrows the cases for this call. A single
            # route already has the contiguous layout it expects.
            if len(self._pools) == 1:
                packed = self._pools[0]
            else:
                packed = array("q")
                for pool in self._pools:
                    packed.extend(pool)
            self._pool_record = dict(cases=packed, ends=array("q", accumulate(map(len, self._pools))))
            self._stale = False
        replay = self.replay
        batch = self._sample(replay._versions, replay._routes, candidates, replay._retained,
                             self._pool_record, self._sampling,
                             self._positions if commit else array("q", self._positions), losses, replay._outcomes,
                             verdicts)
        return batch["cases"]

    def _grow(self) -> None:
        """Give routes added to the replay since the last call empty pools."""
        added = len(self.replay) - len(self._pools)
        if added > 0:
            self._pools.extend(array("q") for _ in range(added))
            self._positions[-1:-1] = array("q", [0]) * added
            self._stale = True
