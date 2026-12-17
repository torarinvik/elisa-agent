"""Replaying and sampling retained cases through native versions of routes in Elisa (§43.4, §43.5, §43.7).

``NativeReplay`` keeps native routes, their retained cases and what is known of each current version's answers in
arrays that Elisa reads and updates in one call for a whole batch of proposals, the libraries opened once for it. A route is one native expert; each answer is judged
against its case's label by the route's native judge (``nca_judge_v1``) or, without one, by equal bytes. ``gate``
replays the cases of the routes a proposal changes through both versions and accepts it as ``replay_gate`` and
``RouteCatalog.replace`` together would: no changed route may lose more than ``max_losses`` of the cases its retained
baseline got right, nor of those its current version gets right. Versions and judges must answer a case alike
whenever asked, which is what lets the current versions' answers be kept between proposals.

``nca.retention.native_sampled.NativeSampledGate`` decides proposals over the same cases by sampled admission
instead.
"""
from __future__ import annotations

import math
from array import array
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, NamedTuple

from nca import native
from nca.evidence import Issuers
from nca.memory import IndexedRecords, MemoryBackend, MemoryRecord
from nca.objects import Attestation, Ref
from nca.retention import _Baseline, _indexed, _validated_baselines

if TYPE_CHECKING:
    from nca.retention.native_sampled import NativeSampledGate, SampledVerdict

_BASELINE_BYTES = bytes.maketrans(b"01", b"\x00\x01")
_UNKNOWN, _WRONG, _RIGHT = 0, 1, 2
# A replayed proposal's acceptance, cases and calls; each route's losses and wins against its baseline, then its
# current version.
_REPLAY_COLUMNS, _TALLY_COLUMNS = 3, 4
# What a fit did (FittedStatus in the kernel), and a span that holds no fitted parameters.
_REPLAYED, _DECLINED, _NEEDS_ROOM = 0, 1, 2
_PLAIN = -1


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


@dataclass(slots=True)
class _Retained:
    inputs: bytes | bytearray
    input_ends: array[int]
    labels: bytes | bytearray
    label_ends: array[int]
    baseline: bytearray

    def make_writable(self) -> None:
        """Make the first page independently extensible before either column grows."""
        inputs, labels = bytearray(self.inputs), bytearray(self.labels)
        if self.input_ends is self.label_ends:
            self.label_ends = self.label_ends[:]
        self.inputs, self.labels = inputs, labels


class _Prepared(NamedTuple):
    references: tuple[Ref, ...]
    pages: list[_Columns]
    baseline: bytearray


class NativeReplay:
    """Retained cases of native routes, replayed in Elisa for each proposal.

    ``capacity`` bounds an answer's bytes and ``confidence`` is the least chance an answer needs to stand as its
    route's output. At most ``max_cases`` cases are retained.
    """

    def __init__(self, *, capacity: int, max_cases: int, confidence: float = 0.0) -> None:
        if type(capacity) is not int or capacity <= 0 or type(max_cases) is not int or max_cases < 0:
            raise ValueError("an answer's capacity is positive and the retained cases are bounded")
        if not (math.isfinite(confidence) and 0.0 <= confidence <= 1.0):
            raise ValueError("the confidence asked for is a chance")
        module = native.load("episodes")
        if module is None or not hasattr(module, "replay") or not hasattr(module, "pack_retained"):
            raise RuntimeError("native replay requires a compiled episodes extension with replay and pack_retained")
        self._pack_retained = module.pack_retained
        self._replay, self._record = module.replay, getattr(module, "record_answers", None)
        self._select = getattr(module, "consolidate_selected", None)
        self._fit, self._compact = getattr(module, "consolidate_fitted", None), getattr(module, "compact_parameters", None)
        self.capacity, self.max_cases, self.confidence = capacity, max_cases, confidence
        self._paths, self._library_ends = bytearray(), array("q")
        # Fitted versions' parameters, `_arena[_spans[2v]:_spans[2v + 1]]`; room past `_arena_used` is free and
        # `_garbage` bytes before it belong to retired versions.
        self._spans, self._arena = array("q"), bytearray()
        self._arena_used = self._garbage = 0
        self._versions = dict(paths=self._paths, ends=self._library_ends, parameters=self._arena, spans=self._spans)
        # Learners by path, the free version slots and last fit's bytes of each, and the learner of every slot.
        self._learners: dict[bytes, int] = {}
        self._learner_paths: list[bytes] = []
        self._free_slots: list[list[int]] = []
        self._fit_bytes: list[int] = []
        self._slot_learner: dict[int, int] = {}
        self._recorded: Recorded | None = None
        self._row, self._verdict = array("q"), array("q", bytes(8 * _REPLAY_COLUMNS))
        self._replaying: dict[tuple[int, bool], dict[str, int | float | bool]] = {}
        self._libraries: dict[bytes, int] = {}
        self._routes, self._tallies = array("q"), array("q")
        self._owners = array("q")
        self._known, self._outcomes = bytearray(), bytearray()
        self._retained = _Retained(bytearray(), array("q"), bytearray(), array("q"), bytearray())

    def __len__(self) -> int:
        return len(self._routes) // 2

    @property
    def cases(self) -> int:
        """How many cases are retained."""
        return len(self._owners)

    def library(self, path: Path) -> int:
        """The index of a native library, registered once; versions and judges name libraries by it."""
        encoded = native.library_path(path)
        if encoded not in self._libraries:
            self._libraries[encoded] = self._entry(encoded)
        return self._libraries[encoded]

    def _entry(self, encoded: bytes) -> int:
        """A new version entry for a library's encoded path, plain until a learner fits it."""
        self._paths += encoded
        self._library_ends.append(len(self._paths))
        self._spans.extend((_PLAIN, _PLAIN))
        return len(self._library_ends) - 1

    def learner(self, path: Path) -> int:
        """The index of a learner library, registered once: it exports ``nca_fit_v1`` and ``nca_fitted_step_v1``
        (see ``native/abi/expert_abi.elisa``), and `consolidate_fitted` fits versions with it."""
        encoded = native.library_path(path)
        if encoded not in self._learners:
            self._learners[encoded] = len(self._learner_paths)
            self._learner_paths.append(encoded)
            self._free_slots.append([])
            self._fit_bytes.append(0)
        return self._learners[encoded]

    def route(self, current: int, *, judge: int | None = None) -> int:
        """Add a route whose current version is a registered library, judged by another or by equal bytes."""
        if not self._is_library(current) or (judge is not None and not self._is_library(judge)):
            raise IndexError("no library has this index")
        self._routes.extend((current, -1 if judge is None else judge))
        self._tallies.extend((0, 0, 0, 0))
        return len(self) - 1

    def retain(self, route: int, input: bytes, label: bytes, *, passed: bool) -> int:
        """Retain a case of a route with whether its trusted baseline was right, and return its index."""
        if not 0 <= route < len(self):
            raise IndexError("no route has this index")
        if not input or not label:
            raise ValueError("a retained case has an input and a label")
        index = len(self._owners)
        if index >= self.max_cases:
            raise ValueError("retained replay exceeds case budget")
        columns = self._retained
        if type(columns.inputs) is bytes:
            columns.make_writable()
        self._owners.append(route)
        columns.inputs += input
        columns.input_ends.append(len(columns.inputs))
        columns.labels += label
        columns.label_ends.append(len(columns.labels))
        columns.baseline.append(1 if passed else 0)
        self._known.append(_UNKNOWN)
        self._outcomes.append(0)
        return index

    def retain_attested(self, memory: MemoryBackend, retained: Sequence[Attestation], issuers: Issuers,
                        routes: Mapping[str, int], case: Callable[[MemoryRecord], tuple[bytes, bytes]]) -> None:
        """Retain the cases of trusted evaluation attestations, validated as ``replay_gate`` does: ``routes`` names
        the route of each attested identity and ``case`` reads a record's input and label."""
        for route, batch in self._prepare_attested(memory, retained, issuers, routes, case, {}).items():
            self._retain_prepared(route, batch)

    def _pack_page(self, inputs: Sequence[bytes], labels: Sequence[bytes], input_start: int, label_start: int) -> _Columns:
        input_ends = array("q", [0]) * len(inputs)
        data = self._pack_retained(inputs, input_start, input_ends)
        if labels is inputs and input_start == label_start:
            return _Columns(data, input_ends, data, input_ends)
        label_ends = array("q", [0]) * len(labels)
        targets = self._pack_retained(labels, label_start, label_ends)
        return _Columns(data, input_ends, targets, label_ends)

    def _retain_prepared(self, route: int, batch: _Prepared) -> None:
        """Publish only after every route has passed native preflight."""
        count = len(batch.references)
        if not count:
            return
        columns = self._retained
        if not self._owners and len(batch.pages) == 1:
            # This page is private. Native consumers borrow it read-only.
            columns.inputs, columns.input_ends, columns.labels, columns.label_ends = batch.pages[0]
        else:
            if type(columns.inputs) is bytes:
                columns.make_writable()
            for page in batch.pages:
                columns.inputs += page.inputs
                columns.labels += page.labels
                columns.input_ends.extend(page.input_ends)
                columns.label_ends.extend(page.label_ends)
        columns.baseline.extend(batch.baseline)
        self._owners.extend(array("q", [route]) * count)
        self._known.extend(bytes([_UNKNOWN]) * count)
        self._outcomes.extend(bytes(count))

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
                    index = owners if self._owners[owners] == route else None
                else:
                    index = owners.get(route) if owners is not None else None
                known = unseen.get(reference) if index is None else "01"[self._retained.baseline[index]]
                if known is None:
                    available -= 1
                    if available < 0:
                        raise ValueError("retained replay exceeds case budget")
                    unseen[reference] = bit
                elif known != bit:
                    raise ValueError("trusted retained outcomes disagree")

        # Finish all user conversions before publishing any replay index.
        prepared: dict[int, _Prepared] = {}
        input_start, label_start = len(self._retained.inputs), len(self._retained.labels)
        for route, row in pending.items():
            references, outcomes = (tuple(row), "".join(row.values())) if isinstance(row, dict) else row
            pages: list[_Columns] = []
            if references and type(case) is PayloadSlices and isinstance(memory, IndexedRecords):
                baseline_bits = bytearray(outcomes, "ascii").translate(_BASELINE_BYTES)
                for columns in memory._payload_columns(references, case.input, case.label, input_start, label_start):
                    if columns is None:
                        raise ValueError("a retained case has an input and a label")
                    page = _Columns(*columns)
                    pages.append(page)
                    input_start += len(page.inputs)
                    label_start += len(page.labels)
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
                    page = self._pack_page(inputs, labels, input_start, label_start)
                    pages.append(page)
                    input_start += len(page.inputs)
                    label_start += len(page.labels)
            prepared[route] = _Prepared(references, pages, baseline_bits)
        if self.cases != start:
            raise RuntimeError("replay changed during case conversion")
        return prepared

    def encode(self, proposals: Sequence[Mapping[int, int]]) -> array[int]:
        """Proposals as ``replay_encoded`` reads them: a row for each, each route's candidate library or -1. A row
        stays valid until another route is added."""
        width = len(self)
        rows = array("q", [-1]) * (width * len(proposals))
        for row, candidates in enumerate(proposals):
            if not all(type(route) is int and 0 <= route < width and self._is_library(version)
                       for route, version in candidates.items()):
                raise IndexError("a candidate names no route or no library")
            for route, version in candidates.items():
                rows[row * width + route] = version
        return rows

    def gate(self, candidates: Mapping[int, int], *, max_losses: int = 0, install: bool = False) -> ReplayVerdict:
        """Replay a proposal giving routes candidate versions, by library index; installed if accepted and asked."""
        row = self._proposal_row()
        try:
            for route, version in candidates.items():
                if type(route) is not int or not 0 <= route < len(row) or not self._is_library(version):
                    raise IndexError("a candidate names no route or no library")
                row[route] = version
            self.replay_encoded(row, self._verdict, self._tallies, max_losses=max_losses, install=install)
        finally:
            for route in candidates:
                if type(route) is int and 0 <= route < len(row):
                    row[route] = -1
        verdict = self._verdict
        return ReplayVerdict(verdict[0] == 1, verdict[1], verdict[2])

    def _proposal_row(self) -> array[int]:
        """The reusable one-proposal row, every route without a candidate, and tallies sized to the routes."""
        width = len(self._routes) // 2
        if len(self._row) != width:
            self._row = array("q", [-1]) * width
        if len(self._tallies) != _TALLY_COLUMNS * width:
            self._tallies = array("q", bytes(8 * _TALLY_COLUMNS * width))
        return self._row

    def _gate_route(self, route: int, candidate: int, max_losses: int) -> ReplayVerdict:
        """`gate` for one route's checked candidate, installed if accepted: a consolidation's every step."""
        row, verdict = self._proposal_row(), self._verdict
        row[route] = candidate
        try:
            self._replay(self._versions, self._routes, row, self._owners, self._retained,
                         self._settings(max_losses, True), self._known, self._outcomes, self._tallies, verdict)
        finally:
            row[route] = -1
        return ReplayVerdict(verdict[0] == 1, verdict[1], verdict[2])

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
        batch = self._replay(self._versions, self._routes, candidates, self._owners, self._retained,
                             self._settings(max_losses, install), self._known, self._outcomes, tallies, verdicts)
        return batch["cases"]

    def _settings(self, max_losses: int, install: bool) -> dict[str, int | float | bool]:
        """How a replay is asked and gated, as the kernel reads it."""
        replaying = self._replaying.get((max_losses, install))
        if replaying is None:
            if type(max_losses) is not int or max_losses < 0:
                raise ValueError("replay budgets must be nonnegative integers")
            replaying = self._replaying[max_losses, install] = dict(
                capacity=self.capacity, confidence=self.confidence, max_losses=max_losses, install=bool(install))
        return replaying

    def record(self, cases: Sequence[int], *, room: int | None = None, route: int | None = None,
               into: Recorded | None = None) -> Recorded:
        """Ask each chosen case of its route's current version, in one crossing, and keep the answers (§43.10).

        ``room`` bounds the answers' bytes; it must leave a whole answer's capacity before every case, which the
        default, a capacity for each case, always does. With ``route``, every case must be that route's. ``into``
        gives an earlier recording of as many cases whose buffers this one overwrites instead of making new ones.
        """
        chosen = cases if isinstance(cases, array) and cases.typecode == "q" else array("q", cases)
        room = self.capacity * len(chosen) if room is None else room
        if type(room) is not int or room < 0:
            raise ValueError("the room for answers is a nonnegative number of bytes")
        return self._recording(chosen, room, -1 if route is None else route, into)

    def _recording(self, chosen: array[int], room: int, route: int, into: Recorded | None) -> Recorded:
        """`record` once its cases are packed and its room checked, reusing ``into``'s buffers where they fit."""
        if self._record is None:
            raise RuntimeError("recording answers requires a compiled episodes extension with record_answers")
        if into is not None and len(into.answers) == room and len(into.ends) == len(chosen):
            answers, ends = into.answers, into.ends
        else:
            answers, ends = bytearray(room), array("q", bytes(8 * len(chosen)))
        recording = self._record(self._versions, self._routes, self._owners, self._retained,
                                 chosen, route, self.capacity, self.confidence, answers, ends)
        return Recorded(chosen, answers, ends, recording["answered"])

    def install(self, route: int, version: int) -> int:
        """Make a registered library a route's current version, forgetting what was known of the old one's
        answers, and return the library it replaces; a fitted version that no route names any more is retired."""
        if not 0 <= route < len(self) or not self._is_library(version):
            raise IndexError("no route or no library has this index")
        replaced = self._routes[2 * route]
        self._routes[2 * route] = version
        for case, owner in enumerate(self._owners):
            if owner == route:
                self._known[case] = _UNKNOWN
        if replaced not in self._routes:
            self._retire(replaced)
        return replaced

    def consolidate(self, route: int, distill: Callable[[Recorded], Path | int], cases: Sequence[int], *,
                    max_losses: int = 0, sampler: NativeSampledGate | None = None) -> NativeConsolidation:
        """Fit a compact version to a route's own recorded behaviour and install it only if the gate admits it.

        ``distill`` is given what the current version answers on ``cases`` and returns the candidate's library,
        by path or by the index it is registered under; it sees no label, and the recording it is given is
        overwritten by this route's next consolidation. Without ``sampler`` every retained case of the route is replayed; with one, the
        decision draws fresh cases, and ``cases`` must already have been drawn (Theorem 43.1). Elisa refuses
        cases that are not the route's.
        """
        if type(route) is not int or not 0 <= route < len(self._routes) // 2:
            raise IndexError("no route has this index")
        chosen = cases if type(cases) is array and cases.typecode == "q" else array("q", cases)
        if sampler is not None and not sampler.unused(route).isdisjoint(chosen):
            raise ValueError("consolidation must not train on cases the gate has not drawn")
        recorded = self._recorded = self._recording(chosen, self.capacity * len(chosen), route, self._recorded)
        fitted, replaced = distill(recorded), self._routes[2 * route]
        candidate = self.library(fitted) if isinstance(fitted, Path) else fitted
        if not self._is_library(candidate):
            raise IndexError("the fitter named no registered library")
        verdict: ReplayVerdict | SampledVerdict
        if sampler is None:
            verdict = self._gate_route(route, candidate, max_losses)
        else:
            verdict = sampler.decide({route: candidate})
            if verdict.accepted:
                self.install(route, candidate)
        # A library still serves if any route names it as its version or its judge.
        retired = (replaced,) if verdict.accepted and replaced not in self._routes else ()
        return NativeConsolidation(verdict, candidate, len(chosen), retired)

    def consolidate_selected(self, route: int, options: Sequence[int], cases: Sequence[int], *,
                             max_losses: int = 0) -> NativeConsolidation | None:
        """Consolidate a route by selection, in one Elisa call (§43.10).

        The current version's answers on ``cases`` are recorded, the first of the registered libraries
        ``options`` that reproduces every one of them, abstentions included, becomes the candidate, and it is
        installed only if the replay gate admits it. ``None`` where no option reproduces the recording.
        """
        if self._select is None:
            raise RuntimeError("selection requires a compiled episodes extension with consolidate_selected")
        chosen = cases if isinstance(cases, array) and cases.typecode == "q" else array("q", cases)
        offered = options if isinstance(options, array) and options.typecode == "q" else array("q", options)
        width, room, into = len(self), self.capacity * len(chosen), self._recorded
        if into is None or len(into.answers) != room or len(into.ends) != len(chosen):
            into = Recorded(chosen, bytearray(room), array("q", bytes(8 * len(chosen))), 0)
        self._recorded = into
        if len(self._tallies) != _TALLY_COLUMNS * width:
            self._tallies = array("q", bytes(8 * _TALLY_COLUMNS * width))
        verdict, replaced = self._verdict, self._routes[2 * route] if 0 <= route < width else -1
        candidate = self._select(self._versions, self._routes, self._owners, self._retained,
                                 self._settings(max_losses, True), self._known, self._outcomes, self._tallies,
                                 verdict, route, offered, chosen, into.answers, into.ends)
        if candidate < 0:
            return None
        accepted = verdict[0] == 1
        retired = (replaced,) if accepted and replaced not in self._routes else ()
        return NativeConsolidation(ReplayVerdict(accepted, verdict[1], verdict[2]), candidate, len(chosen), retired)

    def consolidate_fitted(self, route: int, learner: int, cases: Sequence[int], *,
                           max_losses: int = 0) -> NativeConsolidation | None:
        """Consolidate a route by fitting, in one Elisa call (§43.10).

        The current version's answers on ``cases`` are recorded, the registered ``learner`` fits parameters to
        them, and the fitted version is installed only if the replay gate admits it. ``None`` where the learner
        declines. A fitted version that no route names any more is retired: its slot and parameters are reused.
        """
        if self._fit is None or self._compact is None:
            raise RuntimeError("fitting requires a compiled episodes extension with consolidate_fitted")
        if type(route) is not int or not 0 <= route < len(self):
            raise IndexError("no route has this index")
        if type(learner) is not int or not 0 <= learner < len(self._learner_paths):
            raise IndexError("no learner has this index")
        chosen = cases if isinstance(cases, array) and cases.typecode == "q" else array("q", cases)
        into = self._recorded
        if into is None or len(into.answers) != self.capacity * len(chosen) or len(into.ends) != len(chosen):
            into = self._recorded = Recorded(chosen, bytearray(self.capacity * len(chosen)),
                                             array("q", bytes(8 * len(chosen))), 0)
        self._proposal_row()
        slot, verdict, replaced = self._slot(learner), self._verdict, self._routes[2 * route]
        try:
            self._make_room(self._fit_bytes[learner])
            while True:
                fitting = dict(slot=slot, room_first=self._arena_used, room_stop=len(self._arena))
                fitted = self._fit(self._paths, self._library_ends, self._spans, self._arena, self._routes,
                                   self._owners, self._retained, self._settings(max_losses, True), self._known,
                                   self._outcomes, self._tallies, verdict, route, fitting, chosen, into.answers,
                                   into.ends)
                if fitted["status"] != _NEEDS_ROOM:
                    break
                self._make_room(fitted["bytes"])
        except BaseException:
            self._free_slots[learner].append(slot)
            raise
        accepted = fitted["status"] == _REPLAYED and verdict[0] == 1
        if fitted["status"] == _REPLAYED:
            self._fit_bytes[learner] = fitted["bytes"]
        if accepted:
            self._arena_used += fitted["bytes"]
        else:
            self._free_slots[learner].append(slot)
        if fitted["status"] == _DECLINED:
            return None
        retired = (replaced,) if accepted and replaced not in self._routes else ()
        for version in retired:
            self._retire(version)
        return NativeConsolidation(ReplayVerdict(accepted, verdict[1], verdict[2]), slot, len(chosen), retired)

    def fitted(self, learner: int, parameters: bytes) -> int:
        """Register a version a learner fitted elsewhere, such as an acquired one, by its parameters. Like any
        fitted version it is retired once an `install` or a consolidation replaces it and no route names it."""
        if type(learner) is not int or not 0 <= learner < len(self._learner_paths):
            raise IndexError("no learner has this index")
        if not parameters:
            raise ValueError("a fitted version has parameters")
        self._make_room(len(parameters))
        slot, first = self._slot(learner), self._arena_used
        self._arena[first:first + len(parameters)] = parameters
        self._spans[2 * slot], self._spans[2 * slot + 1] = first, first + len(parameters)
        self._arena_used += len(parameters)
        return slot

    def _slot(self, learner: int) -> int:
        """A free version slot named by the learner's path: a retired one of its own, or a new entry."""
        free = self._free_slots[learner]
        if free:
            return free.pop()
        slot = self._entry(self._learner_paths[learner])
        self._slot_learner[slot] = learner
        return slot

    def _retire(self, version: int) -> None:
        """Free a fitted version no route names: its parameters become garbage and its slot its learner's."""
        learner = self._slot_learner.get(version)
        if learner is None or self._spans[2 * version] == _PLAIN:
            return
        self._garbage += self._spans[2 * version + 1] - self._spans[2 * version]
        self._spans[2 * version] = self._spans[2 * version + 1] = _PLAIN
        self._free_slots[learner].append(version)

    def _make_room(self, needed: int) -> None:
        """At least ``needed`` free bytes past the live parameters: compacted in Elisa when retired ones would make
        the room, else the arena doubled or grown to fit."""
        if len(self._arena) - self._arena_used >= needed:
            return
        if len(self._arena) - self._arena_used + self._garbage >= needed:
            if self._compact is None:
                raise RuntimeError("parameter compaction requires the native compact_parameters entry")
            self._arena_used, self._garbage = self._compact(self._spans, self._arena), 0
        if len(self._arena) - self._arena_used < needed:
            self._arena.extend(bytes(max(needed - (len(self._arena) - self._arena_used), len(self._arena))))

    def tally(self, route: int) -> tuple[int, int, int, int]:
        """A route's losses and wins against its retained baseline, then against its current version, in the last
        proposal that changed it."""
        losses, wins, current_losses, current_wins = self._tallies[4 * route:4 * route + 4]
        return losses, wins, current_losses, current_wins

    def outcome(self, case: int) -> bool:
        """Whether the last candidate to replay a case answered it rightly."""
        return self._outcomes[case] == 1

    def known(self, case: int) -> bool | None:
        """Whether the current version of a case's route answers it rightly, if that is known yet."""
        return None if self._known[case] == _UNKNOWN else self._known[case] == _RIGHT

    def owner(self, case: int) -> int:
        """The route a retained case belongs to."""
        return self._owners[case]

    def current(self, route: int) -> int:
        """The library of a route's current version."""
        return self._routes[2 * route]

    def _is_library(self, index: int) -> bool:
        """A registered library or a live fitted version; a learner's free slot is neither."""
        return (type(index) is int and 0 <= index < len(self._library_ends)
                and not (index in self._slot_learner and self._spans[2 * index] == _PLAIN))
