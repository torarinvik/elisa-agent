"""Batches of numeric judgements and questions for an inquiring learner whose readings and actions are already
numbered (THEORY §54): rows of int64 codes with a column per probe, int64 action IDs and boolean verdicts."""

from array import array
from collections.abc import Hashable, Sequence
from dataclasses import dataclass
from functools import cached_property
from operator import index
from threading import Lock
from typing import Any, NamedTuple, NoReturn, Self, SupportsIndex

import numpy as np

from nca import native


def _kernel() -> Any:
    module = native.load("inquiry")
    if module is None:
        raise RuntimeError("an inquiring learner requires the compiled inquiry kernel")
    return module


class InquiryActionCatalog:
    """Stable action IDs for repeated indexed inquiry batches."""

    def __init__(self, actions: Sequence[Hashable]) -> None:
        labels = tuple(actions)
        indices = {label: position for position, label in enumerate(labels)}
        if len(indices) != len(labels):
            raise ValueError("indexed inquiry action labels must be distinct")
        self._labels, self._indices = labels, indices

    @cached_property
    def _text_labels(self) -> tuple[Hashable, ...] | None:
        labels = self._labels
        return labels if 0 < len(labels) <= 8 and all(type(label) is str for label in labels) else None

    @property
    def actions(self) -> tuple[Hashable, ...]:
        return self._labels

    def prepare(self, actions: Sequence[Hashable]) -> "PreparedInquiryActions":
        """Encode a reusable action column, raising KeyError for an unknown label."""
        kernel = native.load("episodes") if type(actions) is tuple and actions else None
        encode = getattr(kernel, "encode_catalog_actions", None)
        text_labels = self._text_labels
        match = getattr(kernel, "match_text_catalog_actions", None) if text_labels is not None else None
        if encode is None:
            codes = np.fromiter(map(self._indices.__getitem__, actions), dtype=np.int64)
        else:
            codes = np.empty(len(actions), dtype=np.int64)
            # Identity runs no Python code; labels from the first miss on are looked up in order.
            matched = match(actions, text_labels, codes) if match is not None else 0
            if matched < 0:
                raise ValueError("invalid inquiry action column")
            if matched < len(actions):
                rest = actions[matched:] if matched else actions
                if not encode(rest, self._indices, codes[matched:]):
                    raise ValueError("invalid inquiry action column")
        codes.flags.writeable = False
        return PreparedInquiryActions(self, codes)


@dataclass(frozen=True, slots=True, eq=False)
class PreparedInquiryActions:
    """A read-only column made by an InquiryActionCatalog for repeated use."""

    _catalog: InquiryActionCatalog
    _codes: np.ndarray


class IndexedInquiryRound(NamedTuple):
    """The current view and the votes for one online batch."""

    view: np.ndarray
    votes: np.ndarray


class IndexedInquiryReplay(NamedTuple):
    """The final probe order, its length at each batch, and the query votes."""

    view: np.ndarray
    lengths: np.ndarray
    votes: np.ndarray


class IndexedInquiryScheduleError(ValueError):
    """The completed prefix of a rejected retained schedule, if any."""

    def __init__(self, completed: IndexedInquiryReplay | None) -> None:
        super().__init__("invalid or exhausted indexed inquiry schedule")
        self.completed = completed


_PROBE_DTYPE = np.dtype(np.int64)
_VOTE_DTYPE = np.dtype(np.float64)
_SIGNED_64_FORMATS = ("q", "l") if array("l").itemsize == 8 else ("q",)


def _opened(kernel: Any, probes: int, actions: int, largest: int, keep: float, odds: bool, price: float,
            limit: int) -> Any:
    """A learner without judgements whose view grows plainly."""
    if actions < 0:
        raise ValueError("the number of actions is non-negative")
    return kernel.create(probes, actions, largest, float(keep), float(price), limit, -1, bool(odds), False, False, False,
                         False, False, range(probes), (), 0)


def _probe_capacity(width: int, limit: int | None) -> tuple[int, int]:
    bound = -1 if limit is None else index(limit)
    return bound, width if bound < 0 else min(width, bound)


class IndexedInquirySession:
    """An online inquiry whose history and counts are owned by Elisa."""

    __slots__ = ("_kernel", "_handle", "_probes", "_capacity", "_lock", "_catalog")

    def __init__(self, probes: int, *, largest: int, action_count: int | None = None,
                 catalog: InquiryActionCatalog | None = None, keep: float = 0.,
                 odds: bool = False, price: float = 1., limit: int | None = None) -> None:
        if (action_count is None) == (catalog is None):
            raise ValueError("supply an action count or an action catalog")
        self._catalog = catalog
        if catalog is not None:
            action_count = len(catalog.actions)
        self._kernel = _kernel()
        self._lock = Lock()
        self._probes = index(probes)
        bound, self._capacity = _probe_capacity(self._probes, limit)
        try:
            self._handle = _opened(self._kernel, self._probes, index(action_count), largest, keep, odds, price, bound)
        except self._kernel.EpisodeError as error:
            raise ValueError("invalid indexed inquiry configuration") from error

    def _action_codes(self, actions: np.ndarray | PreparedInquiryActions) -> np.ndarray:
        if isinstance(actions, PreparedInquiryActions):
            if actions._catalog is not self._catalog:
                raise ValueError("prepared actions must use the session's catalog")
            return actions._codes
        return actions

    def step(self, rows: np.ndarray, actions: np.ndarray | PreparedInquiryActions, good: np.ndarray,
             queries: np.ndarray, asked: np.ndarray | PreparedInquiryActions) -> IndexedInquiryRound:
        """Admit a batch, then answer full-width queries over the resulting view."""
        rows, action_codes, good, queries, query_codes = _indexed_columns(
            rows, self._action_codes(actions), good, queries, self._action_codes(asked),
        )
        if rows.shape[1] != self._probes:
            raise ValueError("inquiry readings must use the session's probe width")
        view, votes = self._step(
            np.ascontiguousarray(rows), np.ascontiguousarray(action_codes),
            np.ascontiguousarray(good).view(np.uint8), np.ascontiguousarray(queries),
            np.ascontiguousarray(query_codes),
        )
        return IndexedInquiryRound(view, votes)

    def step_packed(self, rows: memoryview, actions: memoryview, good: memoryview,
                    queries: memoryview, asked: memoryview) -> tuple[np.ndarray, np.ndarray]:
        """Return owned (view, votes) immediately for one flat, contiguous round.

        Supply native signed 64-bit readings and action IDs, and unsigned byte
        verdicts (0 or 1). Flatten both reading matrices in row-major order
        using the session's probe width. Inputs are borrowed only for this call.
        """
        if (type(rows) is not memoryview or type(actions) is not memoryview or type(good) is not memoryview
                or type(queries) is not memoryview or type(asked) is not memoryview):
            raise TypeError("expected packed memoryviews")
        if (rows.format not in _SIGNED_64_FORMATS or actions.format not in _SIGNED_64_FORMATS
                or good.format != "B" or queries.format not in _SIGNED_64_FORMATS or asked.format not in _SIGNED_64_FORMATS):
            raise TypeError("expected native int64 columns and unsigned byte verdicts")
        if (rows.ndim != 1 or actions.ndim != 1 or good.ndim != 1 or queries.ndim != 1 or asked.ndim != 1
                or not (rows.c_contiguous and actions.c_contiguous and good.c_contiguous
                        and queries.c_contiguous and asked.c_contiguous)):
            raise ValueError("expected flat contiguous inquiry columns")
        return self._step(rows, actions, good, queries, asked)

    def _step(self, rows: np.ndarray | memoryview, actions: np.ndarray | memoryview,
              good: np.ndarray | memoryview, queries: np.ndarray | memoryview,
              asked: np.ndarray | memoryview) -> tuple[np.ndarray, np.ndarray]:
        view = np.empty(self._capacity, _PROBE_DTYPE)
        votes = np.empty((len(asked), 2), _VOTE_DTYPE)
        with self._lock:
            if self._handle is None:
                raise RuntimeError("indexed inquiry session is closed")
            try:
                held = self._kernel.step(self._handle, rows, actions, good, queries, asked, votes, view)
            except self._kernel.EpisodeError as error:
                raise ValueError("invalid indexed inquiry round") from error
        return (view if held == self._capacity else view[:held]), votes

    def replay(self, rows: np.ndarray, actions: np.ndarray | PreparedInquiryActions, good: np.ndarray,
               ends: np.ndarray, queries: np.ndarray, asked: np.ndarray | PreparedInquiryActions,
               query_ends: np.ndarray) -> IndexedInquiryReplay:
        """Admit and answer several ready batches without resetting the learner.

        Each pair of cumulative ends delimits one batch of judgments and
        full-width queries. The final view's prefixes reconstruct the view at
        each batch. A malformed schedule admits nothing. A recoverable solver
        failure exposes the admitted prefix in `IndexedInquiryScheduleError.completed`.
        """
        rows, action_codes, good, queries, query_codes = _indexed_columns(
            rows, self._action_codes(actions), good, queries, self._action_codes(asked),
        )
        ends, query_ends = _indexed_ends(ends, query_ends)
        if rows.shape[1] != self._probes:
            raise ValueError("inquiry readings must use the session's probe width")
        view = np.empty(self._capacity, _PROBE_DTYPE)
        lengths = np.empty(len(ends), dtype=np.int64)
        votes = np.empty((len(query_codes), 2), dtype=np.float64)
        with self._lock:
            if self._handle is None:
                raise RuntimeError("indexed inquiry session is closed")
            kernel = self._kernel
            try:
                held = kernel.replay(
                    self._handle, rows.ravel(), np.ascontiguousarray(action_codes),
                    np.ascontiguousarray(good).view(np.uint8), np.ascontiguousarray(ends),
                    queries.ravel(), np.ascontiguousarray(query_codes), np.ascontiguousarray(query_ends),
                    view, lengths, votes.ravel(),
                )
            except kernel.EpisodeError as error:
                count = np.count_nonzero(lengths >= 0)
                completed = None
                if count:
                    completed = IndexedInquiryReplay(view[:lengths[count - 1]], lengths[:count],
                                                     votes[:query_ends[count - 1]])
                raise IndexedInquiryScheduleError(completed) from error
        return IndexedInquiryReplay(view if held == self._capacity else view[:held], lengths, votes)

    def close(self) -> None:
        """Release the retained native state now. Later calls raise RuntimeError."""
        with self._lock:
            handle, self._handle = self._handle, None
            if handle is not None:
                self._kernel.close(handle)

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *exc: object) -> None:
        self.close()

    def __reduce_ex__(self, protocol: SupportsIndex) -> NoReturn:
        raise TypeError("indexed inquiry sessions own native state and cannot be copied or pickled")


def _indexed_columns(rows: np.ndarray, actions: np.ndarray, good: np.ndarray,
                     queries: np.ndarray, asked: np.ndarray) -> tuple[np.ndarray, ...]:
    rows, actions, good, queries, asked = map(np.asarray, (rows, actions, good, queries, asked))
    if (rows.ndim != 2 or queries.ndim != 2 or rows.shape[1] != queries.shape[1]
            or actions.shape != (len(rows),) or good.shape != actions.shape
            or asked.shape != (len(queries),)):
        raise ValueError("expected aligned judgment and query columns")
    if (good.dtype != np.bool_ or rows.dtype != np.int64 or actions.dtype != np.int64
            or queries.dtype != np.int64 or asked.dtype != np.int64):
        raise TypeError("expected int64 inquiry columns and boolean verdicts")
    return rows, actions, good, queries, asked


def _indexed_ends(ends: np.ndarray, query_ends: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    ends, query_ends = np.asarray(ends), np.asarray(query_ends)
    if ends.ndim != 1 or query_ends.shape != ends.shape:
        raise ValueError("judgment and query batch ends must have the same shape")
    if ends.dtype != np.int64 or query_ends.dtype != np.int64:
        raise TypeError("expected int64 batch ends")
    return ends, query_ends


def replay_indexed_inquiry(rows: np.ndarray, actions: np.ndarray, good: np.ndarray, ends: np.ndarray,
                           queries: np.ndarray, asked: np.ndarray, query_ends: np.ndarray, *,
                           action_count: int, largest: int, keep: float = 0., odds: bool = False,
                           price: float = 1., limit: int | None = None) -> IndexedInquiryReplay:
    """Run a plain coded inquiry from an empty view over a numeric batch schedule.

    Each pair of cumulative ends delimits judgments followed by queries over
    those judgments. Queries contain all probes, in the same order as the
    judgment rows. Action IDs index a catalog of size action_count.
    """
    rows, actions, good, queries, asked = _indexed_columns(rows, actions, good, queries, asked)
    ends, query_ends = _indexed_ends(ends, query_ends)
    width = rows.shape[1]
    bound, capacity = _probe_capacity(width, limit)
    view, lengths = np.empty(capacity, _PROBE_DTYPE), np.empty(len(ends), np.int64)
    votes = np.empty((len(asked), 2), _VOTE_DTYPE)
    kernel = _kernel()
    try:
        held = kernel.replay(
            _opened(kernel, width, index(action_count), largest, keep, odds, price, bound),
            rows.ravel(), np.ascontiguousarray(actions), np.ascontiguousarray(good).view(np.uint8),
            np.ascontiguousarray(ends), queries.ravel(), np.ascontiguousarray(asked),
            np.ascontiguousarray(query_ends), view, lengths, votes.ravel(),
        )
    except kernel.EpisodeError as error:
        raise ValueError("invalid indexed inquiry schedule") from error
    return IndexedInquiryReplay(view if held == capacity else view[:held], lengths, votes)
