"""Replaying and sampling retained cases through native versions of routes in Elisa (§43.4, §43.5, §43.7).

``NativeReplay`` holds a store that Elisa keeps (``native/retention/store.elisa.inc``): native routes, their retained
cases and what is known of each current version's answers. One call replays a whole batch of proposals, the libraries
opened once for it. A route is one native expert; each answer is judged
against its case's label by the route's native judge (``nca_judge_v1``) or, without one, by equal bytes. ``gate``
replays the cases of the routes a proposal changes through both versions and accepts it as ``replay_gate`` and
``RouteCatalog.replace`` together would: no changed route may lose more than ``max_losses`` of the cases its retained
baseline got right, nor of those its current version gets right. Versions and judges must answer a case alike
whenever asked, which is what lets the current versions' answers be kept between proposals.

``nca.retention.native_sampled.NativeSampledGate`` decides proposals over the same cases by sampled admission
instead.
"""
from __future__ import annotations

from array import array
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Any, NamedTuple

from nca import native
from nca.evidence import Issuers
from nca.memory import IndexedRecords, MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref
from nca.retention import _Baseline, _indexed, _validated_baselines

if TYPE_CHECKING:
    from nca.retention.native_sampled import NativeSampledGate, SampledVerdict

_BASELINE_BYTES = bytes.maketrans(b"01", b"\x00\x01")
_UNKNOWN, _RIGHT = 0, 2


class ReplayVerdict(NamedTuple):
    """Whether a proposal was accepted, how many retained cases were replayed, and the expert and judge calls."""

    accepted: bool
    cases: int
    calls: int


class Recorded(NamedTuple):
    """What routes' current versions answered on chosen retained cases: the cases, and their answers packed in
    order, ``ends[position]`` the end of the answer to ``cases[position]``. An unanswered case has no bytes, and
    ``answers`` keeps unused room behind the last answer."""

    cases: array[int]
    answers: bytearray
    ends: array[int]
    answered: int

    def answer(self, position: int) -> bytes:
        """The answer to the case at a position, empty if it had none."""
        return bytes(self.answers[self.ends[position - 1] if position else 0:self.ends[position]])


class NativeConsolidation(NamedTuple):
    """A consolidation's verdict, the candidate's library, the examples its fitter was given and the libraries
    left without a route to serve."""

    verdict: ReplayVerdict | SampledVerdict
    candidate: int
    examples: int
    retired: tuple[int, ...]

    @property
    def accepted(self) -> bool:
        return self.verdict.accepted


@dataclass(frozen=True)
class PayloadCase:
    """Convert verified payload bytes to an input and label without needing record metadata."""

    convert: Callable[[bytes], tuple[bytes, bytes]]

    def __call__(self, record: MemoryRecord) -> tuple[bytes, bytes]:
        return self.convert(record.payload)


@dataclass(frozen=True)
class PayloadSlices:
    """Select contiguous input and label bytes from each verified payload.

    Bounds are nonnegative and stop is exclusive. An omitted stop extends
    through the end. Both selections must be nonempty for every case.
    """

    input: slice
    label: slice

    def __post_init__(self) -> None:
        for part in (self.input, self.label):
            if not isinstance(part, slice) or part.step is not None and (
                    type(part.step) is not int or part.step != 1):
                raise ValueError("payload slices require unit stride")
            if any(type(i) is not int or not 0 <= i < 1 << 63 for i in (part.start, part.stop) if i is not None):
                raise ValueError("payload slice bounds must be nonnegative signed integers")
            if part.stop is not None and part.stop <= (part.start or 0):
                raise ValueError("payload slices must be nonempty")

    def __call__(self, record: MemoryRecord) -> tuple[bytes, bytes]:
        return record.payload[self.input], record.payload[self.label]


def _ordered_records(memory: MemoryBackend, references: tuple[Ref, ...]) -> Iterator[MemoryRecord]:
    if references and isinstance(memory, IndexedRecords):
        return memory.get_many(references)
    return (memory.get(reference) for reference in references)


def attested_records(memory: MemoryBackend, baseline: Mapping[Ref, str]) -> Iterator[tuple[Ref, str, MemoryRecord]]:
    """Keep trusted baseline order when loading records from a snapshot page."""
    records = _ordered_records(memory, tuple(baseline))
    for (reference, bit), record in zip(baseline.items(), records, strict=True):
        yield reference, bit, record


class _Columns(NamedTuple):
    inputs: bytes
    input_ends: array[int]
    labels: bytes
    label_ends: array[int]


class _Prepared(NamedTuple):
    references: tuple[Ref, ...]
    pages: list[_Columns]
    baseline: bytearray


def _column(values: Sequence[int]) -> array[int]:
    return values if isinstance(values, array) and values.typecode == "q" else array("q", values)


class NativeReplay:
    """Retained cases of native routes, replayed in Elisa for each proposal.

    ``capacity`` bounds an answer's bytes and ``confidence`` is the least chance an answer needs to stand as its
    route's output. At most ``max_cases`` cases are retained.
    """

    def __init__(self, *, capacity: int, max_cases: int, confidence: float = 0.0) -> None:
        if type(capacity) is not int or capacity <= 0 or type(max_cases) is not int or max_cases < 0:
            raise ValueError("an answer's capacity is positive and the retained cases are bounded")
        if not 0.0 <= confidence <= 1.0:
            raise ValueError("the confidence asked for is a chance")
        kernel: Any = native.load("replaying")
        if kernel is None:
            raise RuntimeError("native replay requires the compiled replaying extension")
        self._kernel = kernel
        self._store = kernel.open_store(capacity, float(confidence), min(max_cases, 2**63 - 1))
        self.capacity, self.max_cases, self.confidence = capacity, max_cases, confidence
        self._recorded: Recorded | None = None

    def __len__(self) -> int:
        return self._kernel.route_count(self._store)

    @property
    def cases(self) -> int:
        """How many cases are retained."""
        return self._kernel.case_count(self._store)

    def library(self, path: Path) -> int:
        """The index of a native library, registered once; versions and judges name libraries by it."""
        return self._kernel.add_library(self._store, native.library_path(path))

    def learner(self, path: Path) -> int:
        """The index of a learner library, registered once: it exports ``nca_fit_v1`` and ``nca_fitted_step_v1``
        (see ``native/abi/expert_abi.elisa``), and `consolidate_fitted` fits versions with it."""
        return self._kernel.add_learner(self._store, native.library_path(path))

    def route(self, current: int, *, judge: int | None = None) -> int:
        """Add a route whose current version is a registered library, judged by another or by equal bytes."""
        if not self._is_library(current) or (judge is not None and not self._is_library(judge)):
            raise IndexError("no library has this index")
        return self._kernel.add_route(self._store, current, -1 if judge is None else judge)

    def retain(self, route: int, input: bytes, label: bytes, *, passed: bool) -> int:
        """Retain a case of a route with whether its trusted baseline was right, and return its index."""
        try:
            return self._kernel.retain(self._store, route, input, label, bool(passed))
        except self._kernel.StoreError as error:
            match error.variant:
                case "Unknown":
                    raise IndexError("no route has this index") from error
                case "Shape":
                    raise ValueError("a retained case has an input and a label") from error
            raise ValueError("retained replay exceeds case budget") from error

    def retain_attested(self, memory: MemoryBackend, retained: Sequence[Attestation], issuers: Issuers,
                        routes: Mapping[str, int], case: Callable[[MemoryRecord], tuple[bytes, bytes]]) -> None:
        """Retain the cases of trusted evaluation attestations, validated as ``replay_gate`` does: ``routes`` names
        the route of each attested identity and ``case`` reads a record's input and label."""
        for route, batch in self._prepare_attested(memory, retained, issuers, routes, case, {}).items():
            self._retain_prepared(route, batch)

    def _pack_page(self, inputs: Sequence[bytes], labels: Sequence[bytes]) -> _Columns:
        input_ends = array("q", [0]) * len(inputs)
        data = self._kernel.pack_retained(inputs, input_ends)
        if labels is inputs:
            return _Columns(data, input_ends, data, input_ends)
        label_ends = array("q", [0]) * len(labels)
        return _Columns(data, input_ends, self._kernel.pack_retained(labels, label_ends), label_ends)

    def _retain_prepared(self, route: int, batch: _Prepared) -> None:
        """Publish only after every route has passed native preflight."""
        first = 0
        for page in batch.pages:
            stop = first + len(page.input_ends)
            self._kernel.retain_columns(self._store, route, *page, memoryview(batch.baseline)[first:stop])
            first = stop

    def _prepare_attested(
        self, memory: MemoryBackend, retained: Sequence[Attestation], issuers: Issuers,
        routes: Mapping[str, int], case: Callable[[MemoryRecord], tuple[bytes, bytes]],
        by_record: Mapping[Ref, int | Mapping[int, int]],
    ) -> dict[int, _Prepared]:
        """Resolve owners, conflicts, capacity and payloads before retaining any case."""
        start = self.cases
        pending: dict[int, _Baseline] = {}
        available = self.max_cases - self.cases
        rows = _validated_baselines(retained, issuers, max_cases=self.max_cases, columns=not by_record)
        for identity, baseline in rows.items():
            route = routes[identity]
            if type(route) is not int or not 0 <= route < len(self):
                raise IndexError("no route has this index")
            # The first identity for a fresh route already has unique, validated keys.
            if not by_record and route not in pending:
                available -= len(baseline) if isinstance(baseline, dict) else len(baseline[0])
                if available < 0:
                    raise ValueError("retained replay exceeds case budget")
                pending[route] = baseline
                continue
            unseen = pending[route] = _indexed(pending.get(route, {}))
            for reference, bit in _indexed(baseline).items():
                owners = by_record.get(reference)
                if isinstance(owners, int):
                    index = owners if self.owner(owners) == route else None
                else:
                    index = owners.get(route) if owners is not None else None
                known = unseen.get(reference) if index is None else "01"[self._standing(index)[1]]
                if known is None:
                    available -= 1
                    if available < 0:
                        raise ValueError("retained replay exceeds case budget")
                    unseen[reference] = bit
                elif known != bit:
                    raise ValueError("trusted retained outcomes disagree")

        # Finish all user conversions before publishing any replay index.
        prepared: dict[int, _Prepared] = {}
        for route, row in pending.items():
            references, outcomes = (tuple(row), "".join(row.values())) if isinstance(row, dict) else row
            pages: list[_Columns] = []
            if references and type(case) is PayloadSlices and isinstance(memory, IndexedRecords):
                baseline_bits = bytearray(outcomes, "ascii").translate(_BASELINE_BYTES)
                for columns in memory._payload_columns(references, case.input, case.label, 0, 0):
                    if columns is None:
                        raise ValueError("a retained case has an input and a label")
                    pages.append(_Columns(*columns))
                if sum(len(page.input_ends) for page in pages) != len(references):
                    raise ValueError("payload count does not match the retained references")
            else:
                inputs: list[bytes] = []
                labels = inputs
                baseline_bits = bytearray()
                if references and type(case) is PayloadCase and isinstance(memory, IndexedRecords):
                    converted: Iterator[tuple[bytes, bytes]] = map(case.convert, memory.get_payloads(references))
                else:
                    converted = (case(record) for record in _ordered_records(memory, references))
                for bit, (data, label) in zip(outcomes, converted, strict=True):
                    if not data or not label:
                        raise ValueError("a retained case has an input and a label")
                    # Share the immutable prefix until a converter supplies a distinct label.
                    if labels is inputs and (label is not data or type(data) is not bytes):
                        labels = inputs.copy()
                    inputs.append(data if type(data) is bytes else bytes(memoryview(data)))
                    if labels is not inputs:
                        labels.append(label if type(label) is bytes else bytes(memoryview(label)))
                    baseline_bits.append(bit == "1")
                if references:
                    pages.append(self._pack_page(inputs, labels))
            prepared[route] = _Prepared(references, pages, baseline_bits)
        if self.cases != start:
            raise RuntimeError("replay changed during case conversion")
        return prepared

    def encode(self, proposals: Sequence[Mapping[int, int]]) -> array[int]:
        """Proposals as ``replay_encoded`` reads them: a row for each, each route's candidate library or -1. A row
        stays valid until another route is added."""
        ends, routes, versions = array("q"), array("q"), array("q")
        for candidates in proposals:
            routes.extend(candidates)
            versions.extend(candidates.values())
            ends.append(len(routes))
        rows = array("q", [0]) * (len(self) * len(proposals))
        try:
            self._kernel.encode_proposals(self._store, ends, routes, versions, rows)
        except self._kernel.StoreError as error:
            raise IndexError("a candidate names no route or no library") from error
        return rows

    def gate(self, candidates: Mapping[int, int], *, max_losses: int = 0, install: bool = False) -> ReplayVerdict:
        """Replay a proposal giving routes candidate versions, by library index; installed if accepted and asked."""
        try:
            accepted, cases, calls = self._kernel.gate_proposal(
                self._store, array("q", candidates), array("q", candidates.values()), _losses(max_losses), install)
        except self._kernel.EpisodeError as error:
            if error.variant != "InvalidContract":
                raise
            raise IndexError("a candidate names no route or no library") from error
        return ReplayVerdict(accepted == 1, cases, calls)

    def replay_encoded(self, candidates: array[int], verdicts: array[int], tallies: array[int], *,
                       max_losses: int = 0, install: bool = False) -> int:
        """Replay encoded proposals in order in one crossing, the libraries opened once for all of them, and return
        the cases replayed.

        Each proposal writes a row of ``verdicts``: 1 if it was accepted, else 0; its cases; and its expert and
        judge calls. It writes a row of ``tallies`` too, each route's losses and wins against its retained
        baseline, then against its current version. With ``install`` an accepted proposal's candidates become the
        current versions before the next proposal is replayed. A proposal changes what is known, and what is
        installed, only if its whole replay succeeds; a failure leaves the proposals before it in place.
        """
        return self._kernel.replay_encoded(self._store, candidates, _losses(max_losses), install, tallies, verdicts)

    def record(self, cases: Sequence[int], *, room: int | None = None, route: int | None = None,
               into: Recorded | None = None) -> Recorded:
        """Ask each chosen case of its route's current version, in one crossing, and keep the answers (§43.10).

        ``room`` bounds the answers' bytes; it must leave a whole answer's capacity before every case, which the
        default, a capacity for each case, always does. With ``route``, every case must be that route's. ``into``
        gives an earlier recording of as many cases whose buffers this one overwrites instead of making new ones.
        """
        chosen = _column(cases)
        room = self.capacity * len(chosen) if room is None else room
        if type(room) is not int or room < 0:
            raise ValueError("the room for answers is a nonnegative number of bytes")
        if into is not None and len(into.answers) == room and len(into.ends) == len(chosen):
            answers, ends = into.answers, into.ends
        else:
            answers, ends = bytearray(room), array("q", bytes(8 * len(chosen)))
        answered = self._kernel.record_answers(self._store, chosen, -1 if route is None else route, answers, ends)
        return Recorded(chosen, answers, ends, answered)

    def install(self, route: int, version: int) -> int:
        """Make a registered library a route's current version, forgetting what was known of the old one's
        answers, and return the library it replaces; a fitted version that no route names any more is retired."""
        try:
            return self._kernel.install_version(self._store, route, version)
        except self._kernel.StoreError as error:
            raise IndexError("no route or no library has this index") from error

    def consolidate(self, route: int, distill: Callable[[Recorded], Path | int], cases: Sequence[int], *,
                    max_losses: int = 0, sampler: NativeSampledGate | None = None) -> NativeConsolidation:
        """Fit a compact version to a route's own recorded behaviour and install it only if the gate admits it.

        ``distill`` is given what the current version answers on ``cases`` and returns the candidate's library,
        by path or by the index it is registered under; it sees no label, and the recording it is given is
        overwritten by this route's next consolidation. Without ``sampler`` every retained case of the route is replayed; with one, the
        decision draws fresh cases, and ``cases`` must already have been drawn (Theorem 43.1). Elisa refuses
        cases that are not the route's.
        """
        self._check_route(route)
        chosen = _column(cases)
        if sampler is not None and not sampler.unused(route).isdisjoint(chosen):
            raise ValueError("consolidation must not train on cases the gate has not drawn")
        recorded = self._recorded = self.record(chosen, route=route, into=self._recorded)
        fitted = distill(recorded)
        candidate = self.library(fitted) if isinstance(fitted, Path) else fitted
        if sampler is None and type(candidate) is int:
            try:
                return self._consolidated(len(chosen), self._kernel.consolidate_version(
                    self._store, route, candidate, _losses(max_losses)))
            except self._kernel.EpisodeError as error:
                if error.variant != "InvalidContract":
                    raise
                raise IndexError("the fitter named no registered library") from error
        if sampler is None or not self._is_library(candidate):
            raise IndexError("the fitter named no registered library")
        verdict, retired = sampler.decide({route: candidate}), ()
        if verdict.accepted:
            replaced = self.install(route, candidate)
            # A library still serves if any route names it as its version or its judge.
            retired = () if self._kernel.is_serving(self._store, replaced) else (replaced,)
        return NativeConsolidation(verdict, candidate, len(chosen), retired)

    def consolidate_selected(self, route: int, options: Sequence[int], cases: Sequence[int], *,
                             max_losses: int = 0) -> NativeConsolidation | None:
        """Consolidate a route by selection, in one Elisa call (§43.10).

        The current version's answers on ``cases`` are recorded, the first of the registered libraries
        ``options`` that reproduces every one of them, abstentions included, becomes the candidate, and it is
        installed only if the replay gate admits it. ``None`` where no option reproduces the recording.
        """
        told = self._kernel.consolidate_selected(self._store, route, _column(options), _column(cases), _losses(max_losses))
        return None if told[0] < 0 else self._consolidated(len(cases), told)

    def consolidate_fitted(self, route: int, learner: int, cases: Sequence[int], *,
                           max_losses: int = 0) -> NativeConsolidation | None:
        """Consolidate a route by fitting, in one Elisa call (§43.10).

        The current version's answers on ``cases`` are recorded, the registered ``learner`` fits parameters to
        them, and the fitted version is installed only if the replay gate admits it. ``None`` where the learner
        declines. A fitted version that no route names any more is retired: its slot and parameters are reused.
        """
        self._check_route(route)
        self._check_learner(learner)
        told = self._kernel.consolidate_fitted(self._store, route, learner, _column(cases), _losses(max_losses))
        return None if told[0] < 0 else self._consolidated(len(cases), told)

    def _consolidated(self, examples: int, told: Sequence[int]) -> NativeConsolidation:
        candidate, accepted, cases, calls, retired = told
        return NativeConsolidation(ReplayVerdict(accepted == 1, cases, calls), candidate, examples,
                                   () if retired < 0 else (retired,))

    def fitted(self, learner: int, parameters: bytes) -> int:
        """Register a version a learner fitted elsewhere, such as an acquired one, by its parameters. Like any
        fitted version it is retired once an `install` or a consolidation replaces it and no route names it."""
        self._check_learner(learner)
        if not parameters:
            raise ValueError("a fitted version has parameters")
        return self._kernel.add_fitted(self._store, learner, parameters)

    def _check_route(self, route: int) -> None:
        if type(route) is not int or not 0 <= route < len(self):
            raise IndexError("no route has this index")

    def _check_learner(self, learner: int) -> None:
        if type(learner) is not int or not self._kernel.is_learner(self._store, learner):
            raise IndexError("no learner has this index")

    def _standing(self, case: int) -> Sequence[int]:
        try:
            return self._kernel.case_standing(self._store, case)
        except self._kernel.StoreError as error:
            raise IndexError("no case has this index") from error

    def tally(self, route: int) -> tuple[int, int, int, int]:
        """A route's losses and wins against its retained baseline, then against its current version, in the last
        proposal that changed it."""
        _, _, losses, wins, current_losses, current_wins = self._route_standing(route)
        return losses, wins, current_losses, current_wins

    def outcome(self, case: int) -> bool:
        """Whether the last candidate to replay a case answered it rightly."""
        return self._standing(case)[3] == 1

    def known(self, case: int) -> bool | None:
        """Whether the current version of a case's route answers it rightly, if that is known yet."""
        known = self._standing(case)[2]
        return None if known == _UNKNOWN else known == _RIGHT

    def owner(self, case: int) -> int:
        """The route a retained case belongs to."""
        return self._standing(case)[0]

    def case(self, case: int) -> tuple[bytes, bytes]:
        """A retained case's input and label."""
        self._standing(case)
        return bytes(self._kernel.case_bytes(self._store, case, False)), bytes(self._kernel.case_bytes(self._store, case, True))

    def current(self, route: int) -> int:
        """The library of a route's current version."""
        try:
            return self._kernel.current_version(self._store, route)
        except self._kernel.StoreError as error:
            raise IndexError("no route has this index") from error

    def _route_standing(self, route: int) -> Sequence[int]:
        try:
            return self._kernel.route_standing(self._store, route)
        except self._kernel.StoreError as error:
            raise IndexError("no route has this index") from error

    def _is_library(self, index: int) -> bool:
        """A registered library or a live fitted version; a learner's free slot is neither."""
        return type(index) is int and -2**63 <= index < 2**63 and self._kernel.is_version(self._store, index)


def _losses(count: int) -> int:
    if type(count) is not int or count < 0:
        raise ValueError("replay budgets must be nonnegative integers")
    return count
