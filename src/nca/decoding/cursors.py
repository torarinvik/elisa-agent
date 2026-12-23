"""Incremental decoding cursors and retained band certificates."""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from typing import TypeVar

import numpy as np

from nca import decoding as _api

Answer = TypeVar("Answer")


class Split:
    """Forward and backward vectors of the decoding programs, in log space,
    kept valid around a cursor so that a change to one symbol's weights is
    rescored from the vectors on either side of it (THEORY §23.4, Theorems
    23.7–23.9). With ``centre`` and ``half``, the programs are restricted to
    counter values within ``half`` of ``centre[k]`` at position ``k``, a band
    fixed for the object's lifetime. A kernel keeps the vectors; without one
    this makes a ``SplitReference``."""

    def __new__(cls, *_: object, **__: object) -> Split:
        native = getattr(_api._NATIVE, "open_cursor", None) is not None
        return super().__new__(cls if native or cls is not Split else SplitReference)

    def __init__(self, log_probs: np.ndarray, alphabet: Sequence[int] = (0, 1, 2),
                 centre: Sequence[int] | None = None, half: int | None = None) -> None:
        self.log_probs = np.array(log_probs, dtype=np.float64, order="C")
        self.alphabet = tuple(alphabet)
        if (self.log_probs.ndim != 2 or not self.alphabet
                or self.log_probs.shape[1] != len(self.alphabet)
                or any(not isinstance(a, (int, np.integer)) or a < 0 for a in self.alphabet)
                or np.any(np.isnan(self.log_probs)) or np.any(np.isposinf(self.log_probs))):
            raise ValueError("requires rows of finite or negative-infinite weights over nonnegative arities")
        m = len(self.log_probs)
        self.arities = _api._native_format_symbols(alphabet, m)
        self.arities.flags.writeable = False
        position = np.arange(m + 1)
        if centre is None and half is None:
            self.low, high = np.zeros(m + 1, dtype=np.int64), m - position
        else:
            if (centre is None or not isinstance(half, (int, np.integer)) or half < 0
                    or len(centre) != m + 1
                    or any(not isinstance(c, (int, np.integer)) for c in centre)):
                raise ValueError("band requires an integer centre per row and nonnegative half-width")
            half = int(half)
            self.low = np.array([max(0, min(m - k + 1, int(c) - half))
                                 for k, c in enumerate(centre)], dtype=np.int64)
            high = np.array([max(-1, min(m - k, int(c) + half))
                             for k, c in enumerate(centre)], dtype=np.int64)
        growth = max(0, min(int(max(self.alphabet)), m + 1) - 1)
        self.high = np.minimum(high, 1 + position * growth)
        self._open()

    def _open(self) -> None:
        native = _api._NATIVE
        try:
            self._cursor = native.open_cursor(self.log_probs.reshape(-1), self.arities, self.low, self.high)
        except native.DecodingError as error:
            raise _api._native_refusal(error, "format decoding") from None

    def _place(self, k: int) -> int:
        if not isinstance(k, (int, np.integer)) or not 0 <= k < len(self.log_probs):
            raise IndexError("symbol index is out of range")
        return int(k)

    def scores(self, k: int, row: np.ndarray) -> tuple[float, float]:
        """``log Z`` and the best log weight with symbol ``k``'s log weights
        replaced by ``row``, from the vectors before and after it."""
        return self._scored(_api._NATIVE.cursor_scores, k, np.asarray(row, dtype=np.float64))

    def _scored(self, kernel: Callable[..., Mapping[str, float]], k: int, row: np.ndarray) -> tuple[float, float]:
        place = self._place(k)
        try:
            if row.ndim == 1:
                score = kernel(self._cursor, place, np.ascontiguousarray(row))
                return score["log_z"], score["log_x"]
        except _api._NATIVE.DecodingError as error:
            if error.variant not in ("Shape", "Malformed"):
                raise _api._native_refusal(error, "format decoding") from None
        raise ValueError("row must contain one finite or negative-infinite weight per arity")

    def best(self, k: int) -> tuple[float, tuple[int, ...]]:
        """The best log weight and a sequence attaining it, traced from the
        max vectors before and after symbol ``k`` (THEORY §23.4, Theorem 23.10).
        If no path has positive weight, return ``(-inf, ())``."""
        place = self._place(k)
        try:
            found = _api._NATIVE.cursor_best(self._cursor, place)
        except _api._NATIVE.DecodingError as error:
            raise _api._native_refusal(error, "format decoding") from None
        return found["log_weight"], tuple(found["arities"])

    def climb(self, k: int, row: np.ndarray) -> tuple[float, float]:
        """Replace symbol ``k``'s log weights by ``row`` and return the new
        ``log Z`` and best log weight. Vectors that depend on symbol ``k`` (forward
        after it, backward before it) stop being current."""
        row = np.asarray(row, dtype=np.float64)
        result = self._scored(_api._NATIVE.cursor_climb, k, row)
        self.log_probs[k] = row
        return result


class CertifiedSplit:
    """Fixed-reference banded cursor with relative-tail and maximum certificates.

    Weights must be probabilities over distinct nonnegative arities (THEORY
    §23.3–23.4). A kernel keeps the cursor and its certificate; without one, or
    for arities it cannot count, this makes a ``CertifiedSplitReference``.
    """

    def __new__(cls, log_probs: np.ndarray | None = None, alphabet: Sequence[int] = (0, 1, 2),
                slack: float = 1e-4) -> CertifiedSplit:
        native = getattr(_api._NATIVE, "open_band", None) is not None and _api._within_native_arities(alphabet)
        return super().__new__(cls if native or cls is not CertifiedSplit else CertifiedSplitReference)

    def __init__(self, log_probs: np.ndarray, alphabet: Sequence[int] = (0, 1, 2),
                 slack: float = 1e-4) -> None:
        if not 0 < slack < 1:
            raise ValueError("slack must be strictly between zero and one")
        self.log_probs = np.array(log_probs, dtype=np.float64, order="C")
        self.alphabet = tuple(alphabet)
        if (self.log_probs.ndim != 2 or not len(self.log_probs)
                or self.log_probs.shape[1] != len(alphabet) or not self.alphabet
                or len(set(self.alphabet)) != len(self.alphabet)
                or any(not isinstance(a, (int, np.integer)) or a < 0 for a in alphabet)):
            raise ValueError("requires nonempty rows over distinct nonnegative arities")
        self.slack = slack
        self._open()

    def _open(self) -> None:
        native = _api._NATIVE
        try:
            self._band = native.open_band(self.log_probs.reshape(-1), np.array(self.alphabet, dtype=np.int64),
                                          self.slack)
        except native.DecodingError as error:
            self._validate(self.log_probs)
            raise _api._native_refusal(error, "band tail") from None

    @property
    def changes(self) -> int:
        """The band holds every sequence with fewer changes from the reference than this."""
        return _api._NATIVE.band_changes(self._band)["changes"]

    @property
    def rebuilds(self) -> int:
        """How often the band was widened."""
        return _api._NATIVE.band_changes(self._band)["rebuilds"]

    @property
    def log_upper(self) -> float | None:
        """The certified bound on the log of all weight, or None since the rows last changed."""
        return _api._NATIVE.band_upper(self._band)

    @staticmethod
    def _validate(rows: np.ndarray) -> None:
        if (np.any(np.isnan(rows)) or np.any(rows > 0)
                or np.any(np.exp(rows).sum(axis=-1) > 1 + 1e-12)):
            raise ValueError("rows must contain log probabilities with mass at most one")

    def _checked(self, k: int, row: np.ndarray | None) -> tuple[int, np.ndarray]:
        """A place and the row to put there, or an empty one to leave what is there."""
        inside = isinstance(k, (int, np.integer)) and 0 <= k < len(self.log_probs)
        if row is not None:
            row = np.asarray(row, dtype=np.float64)
            if row.shape != (len(self.alphabet),):
                raise ValueError("row width must match the alphabet")
            if not inside:
                self._validate(row)
        if not inside:
            raise IndexError("symbol index is out of range")
        return int(k), _NO_ROW if row is None else np.ascontiguousarray(row)

    def _asked(self, kernel: Callable[..., Answer], k: int, row: np.ndarray | None) -> Answer:
        place, given = self._checked(k, row)
        try:
            answer = kernel(self._band, place, given)
        except _api._NATIVE.DecodingError as error:
            self._validate(given)
            # The row may have been taken before a certificate failed.
            self.log_probs[place] = _api._NATIVE.band_row(self._band, place)
            raise _api._native_refusal(error, "format decoding") from None
        if row is not None:
            self.log_probs[place] = given
        return answer

    def normalizer(self, k: int = 0) -> float | None:
        """Upper-bound total accepted weight in log space without tracing an answer."""
        return self._asked(_api._NATIVE.band_bound, k, None)

    def result(self, k: int = 0) -> _api.Banded | None:
        """Widen until both relative slack and exact-maximum certificates hold."""
        found = self._asked(_api._NATIVE.band_result, k, None)
        return None if found is None else _api._banded(found)

    def sequence_risk(self, arities: Sequence[int]) -> float:
        """Upper-bound any accepted sequence's risk, including outside the band.

        Requires a successful result or normalizer certificate for the current rows.
        The normalizer bound
        and relative slack apply independently of which accepted answer is scored
        (THEORY §23.3). This is a model bound, not a floating-point enclosure.
        """
        if len(arities) != len(self.log_probs) or not _api._valid_arities(arities):
            raise ValueError("sequence must be a complete prefix term of matching length")
        try:
            return _api._NATIVE.band_risk(self._band, _api._native_format_symbols(arities, _api._LARGEST_NATIVE_ARITY + 1))
        except _api._NATIVE.DecodingError as error:
            raise _api._native_refusal(error, "format") from None

    def climb(self, k: int, row: np.ndarray) -> _api.Banded | None:
        """Replace one probability row and certify a maximum and its risk."""
        found = self._asked(_api._NATIVE.band_result, k, row)
        return None if found is None else _api._banded(found)

    def climb_normalizer(self, k: int, row: np.ndarray) -> float | None:
        """Replace one probability row and certify only the normalizer."""
        return self._asked(_api._NATIVE.band_bound, k, row)


_NO_ROW = np.empty(0)

from nca.decoding.cursor_reference import (
    CertifiedSplitReference as CertifiedSplitReference,
    SplitReference as SplitReference,
)
