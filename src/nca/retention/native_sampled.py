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
from typing import Any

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
        kernel: Any = replay._kernel
        if type(seed) is int:
            magnitude = abs(seed)
            words = array("I", magnitude.to_bytes(4 * max(1, (magnitude.bit_length() + 31) // 32), "little"))
            if sys.byteorder != "little":
                words.byteswap()
        else:
            # Preserve Python's other seed formats, including integer subclasses.
            words = array("I", random.Random(seed).getstate()[1])
        self._kernel = kernel
        self._samples = kernel.open_samples(float(tolerance), float(confidence), words, type(seed) is not int)
        self.replay, self.tolerance, self.confidence = replay, tolerance, confidence
        self._records: dict[int, Ref] = {}
        # A single case already identifies its route in replay. Only shared
        # evidence needs a route-to-case map.
        self._by_record: dict[Ref, int | dict[int, int]] = {}

    @property
    def decisions(self) -> int:
        """How many decisions have drawn cases."""
        return self._kernel.decisions_made(self._samples)

    def _batch(self, route: int, cases: Sequence[int]) -> array[int]:
        self.replay._check_route(route)
        if type(cases) is array and cases.typecode == "q":
            return cases
        indices = tuple(cases)
        if not all(type(index) is int for index in indices):
            raise ValueError("a pooled case is a retained case of its route")
        try:
            return array("q", indices)
        except OverflowError as error:
            raise ValueError("a pooled case is a retained case of its route") from error

    def add(self, route: int, cases: Sequence[int]) -> None:
        """Shuffle retained cases of a route and place them behind its unused cases."""
        batch = self._batch(route, cases)
        try:
            self._kernel.add_samples(self._samples, self.replay._store, route, batch)
        except self._kernel.EpisodeError as error:
            raise ValueError("a pooled case is a retained case of its route") from error

    def withdraw(self, route: int, cases: Sequence[int]) -> int:
        """Remove cases from this gate and return the number of unused cases lost.

        A previously drawn index stays retired. An unused index may be added
        again explicitly. The underlying replay and its records are unchanged.
        """
        return self._withdraw(route, self._batch(route, cases), retire=False)

    def _withdraw(self, route: int, batch: array[int], *, retire: bool) -> int:
        try:
            return self._kernel.withdraw_samples(self._samples, self.replay._store, route, batch, retire)
        except self._kernel.EpisodeError as error:
            raise ValueError("a pooled case is a retained case of its route") from error

    def add_attested(self, memory: MemoryBackend, retained: Sequence[Attestation], issuers: Issuers,
                     routes: Mapping[str, int], case: Callable[[MemoryRecord], tuple[bytes, bytes]]) -> None:
        """Pool each trusted route/record once, even across aliases and retries."""
        prepared = self.replay._prepare_attested(memory, retained, issuers, routes, case, self._by_record)
        for route, batch in prepared.items():
            if not batch.references and self.knows(route):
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
            self._kernel.add_latest(self._samples, self.replay._store, route, len(batch.references))

    def record_refs(self, *, drawn: bool) -> Iterator[Ref]:
        """Yield only cases with durable provenance, in route and pool order."""
        for route in range(len(self.replay)):
            for index in self._pooled(route, drawn=drawn):
                if (reference := self._records.get(index)) is not None:
                    yield reference

    def withdraw_records(self, references: frozenset[Ref]) -> dict[str, int]:
        """Permanently retire deleted evidence. Losses use decimal route indices."""
        batches: defaultdict[int, array[int]] = defaultdict(lambda: array("q"))
        for reference in references:
            owners = self._by_record.get(reference)
            if owners is None:
                continue
            if isinstance(owners, int):
                batches[self.replay.owner(owners)].append(owners)
            else:
                for route, index in owners.items():
                    batches[route].append(index)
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
        return self._kernel.knows_route(self._samples, route)

    def drawn(self, route: int) -> tuple[int, ...]:
        """A route's cases already drawn, in draw order; no decision will draw them again."""
        return tuple(self._pooled(route, drawn=True))

    def unused(self, route: int) -> frozenset[int]:
        """A route's cases no decision has drawn yet; proposals must not be trained on them."""
        return frozenset(self._pooled(route, drawn=False))

    def remaining(self, route: int) -> int:
        self.replay._check_route(route)
        return self._kernel.remaining_samples(self._samples, self.replay._store, route)

    def _pooled(self, route: int, *, drawn: bool) -> Sequence[int]:
        self.replay._check_route(route)
        return self._kernel.pooled_cases(self._samples, self.replay._store, route, drawn)

    def encode(self, proposals: Sequence[Mapping[int, int]]) -> array[int]:
        """Proposals as ``decide_encoded`` reads them: a row for each, each route's candidate library or -1. A row
        stays valid until another route is added to the replay."""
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
        return self._kernel.decide_encoded(self._samples, self.replay._store, candidates, losses, verdicts, not commit)
