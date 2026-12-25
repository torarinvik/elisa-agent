"""The decoding cursors in NumPy, without kernels and for arities of any size."""

from __future__ import annotations

import math
from collections.abc import Sequence
from itertools import accumulate
from operator import itemgetter

import numpy as np

from nca.decoding.cursors import CertifiedSplit, Split
from reference import formats as _api


class SplitReference(Split):
    """``Split`` with its vectors at hand. Forward vectors ``0 ..= ahead`` and
    backward vectors ``behind ..= m`` are current; ``swept`` counts the
    positions recomputed."""

    def _open(self) -> None:
        self.low, self.high, self.log_probs = map(np.asarray, (self.low, self.high, self.log_probs))
        m = len(self.log_probs)
        # Each row stores only its admitted states, relative to its lower bound.
        lengths = np.maximum(0, self.high - self.low + 1)
        self.width = max(1, int(lengths.max()))
        self.offsets = np.concatenate(([0], np.cumsum(lengths)))
        size = int(self.offsets[-1])
        self.forward = np.full(size, -np.inf)
        self.backward = np.full(size, -np.inf)
        self.forward_max = np.full(size, -np.inf)
        self.backward_max = np.full(size, -np.inf)
        if self.low[0] <= 1 <= self.high[0]:
            self.forward[1 - self.low[0]], self.forward_max[1 - self.low[0]] = 0.0, 0.0
        if self.low[m] <= 0 <= self.high[m]:
            self.backward[self.offsets[m] - self.low[m]] = 0.0
            self.backward_max[self.offsets[m] - self.low[m]] = 0.0
        self.ahead, self.behind, self.swept = 0, m, 0
        self._advance(m)
        self._retreat(0)
        self.swept = 0

    def _row(self, values: np.ndarray, i: int) -> np.ndarray:
        return values[self.offsets[i]:self.offsets[i + 1]]

    def _moves(self, i: int) -> list[tuple[int, int, int, int]]:
        """For each arity ``a`` (index ``j``), the run of in-band states
        ``s ≥ 1`` at position ``i`` whose successor ``s − 1 + a`` is in band at
        ``i + 1``: ``(j, s0, length, t0)``."""
        moves = []
        for j, value in enumerate(self.alphabet):
            a = int(value)
            s0 = max(int(self.low[i]), 1, int(self.low[i + 1]) + 1 - a)
            s1 = min(int(self.high[i]), int(self.high[i + 1]) + 1 - a)
            if s1 >= s0:
                moves.append((j, s0, s1 - s0 + 1, s0 - 1 + a))
        return moves

    def _advance(self, k: int) -> None:
        """Make forward vectors current through position ``k``."""
        while self.ahead < k:
            i = self.ahead
            source, target = self._row(self.forward, i), self._row(self.forward, i + 1)
            source_max, target_max = self._row(self.forward_max, i), self._row(self.forward_max, i + 1)
            target[:] = target_max[:] = -np.inf
            for j, s0, n, t0 in self._moves(i):
                step = self.log_probs[i, j]
                s0 -= int(self.low[i])
                t0 -= int(self.low[i + 1])
                target[t0:t0 + n] = np.logaddexp(
                    target[t0:t0 + n], _api._checked_log_sum(source[s0:s0 + n], step))
                target_max[t0:t0 + n] = np.maximum(
                    target_max[t0:t0 + n], _api._checked_log_sum(source_max[s0:s0 + n], step))
            self.ahead += 1
            self.swept += 1

    def _retreat(self, k: int) -> None:
        """Make backward vectors current from position ``k``."""
        while self.behind > k:
            i = self.behind - 1
            target, source = self._row(self.backward, i), self._row(self.backward, i + 1)
            target_max, source_max = self._row(self.backward_max, i), self._row(self.backward_max, i + 1)
            target[:] = target_max[:] = -np.inf
            for j, s0, n, t0 in self._moves(i):
                step = self.log_probs[i, j]
                s0 -= int(self.low[i])
                t0 -= int(self.low[i + 1])
                target[s0:s0 + n] = np.logaddexp(
                    target[s0:s0 + n], _api._checked_log_sum(source[t0:t0 + n], step))
                target_max[s0:s0 + n] = np.maximum(
                    target_max[s0:s0 + n], _api._checked_log_sum(source_max[t0:t0 + n], step))
            self.behind -= 1
            self.swept += 1

    def scores(self, k: int, row: np.ndarray) -> tuple[float, float]:
        k, row = self._place(k), np.asarray(row, dtype=np.float64)
        if row.shape != (len(self.alphabet),) or np.any(np.isnan(row)) or np.any(np.isposinf(row)):
            raise ValueError("row must contain one finite or negative-infinite weight per arity")
        self._advance(k)
        self._retreat(k + 1)
        log_z = log_x = -np.inf
        for j, s0, n, t0 in self._moves(k):
            if row[j] == -np.inf:
                continue
            s0 -= int(self.low[k])
            t0 -= int(self.low[k + 1])
            suffix = self._row(self.backward, k + 1)[t0:t0 + n]
            prefix = np.where(np.isneginf(suffix), -np.inf, self._row(self.forward, k)[s0:s0 + n])
            sums = _api._checked_log_sum(_api._checked_log_sum(prefix, row[j]), suffix)
            log_z = np.logaddexp(log_z, np.logaddexp.reduce(sums))
            suffix_max = self._row(self.backward_max, k + 1)[t0:t0 + n]
            prefix_max = np.where(np.isneginf(suffix_max), -np.inf,
                                  self._row(self.forward_max, k)[s0:s0 + n])
            best = _api._checked_log_sum(_api._checked_log_sum(prefix_max, row[j]), suffix_max)
            log_x = max(log_x, float(best.max()))
        return float(log_z), log_x

    def best(self, k: int) -> tuple[float, tuple[int, ...]]:
        k = self._place(k)
        self._advance(k)
        self._retreat(k + 1)
        m, alphabet = len(self.log_probs), tuple(map(int, self.alphabet))
        log_x, state, choice = -np.inf, 0, 0
        for j, s0, n, t0 in self._moves(k):
            if self.log_probs[k, j] == -np.inf:
                continue
            source, target = s0 - int(self.low[k]), t0 - int(self.low[k + 1])
            suffix = self._row(self.backward_max, k + 1)[target:target + n]
            prefix = np.where(np.isneginf(suffix), -np.inf,
                              self._row(self.forward_max, k)[source:source + n])
            best = _api._checked_log_sum(_api._checked_log_sum(prefix, self.log_probs[k, j]), suffix)
            t = int(np.argmax(best))
            if best[t] > log_x:
                log_x, state, choice = float(best[t]), s0 + t, j
        if log_x == -np.inf:
            return -np.inf, ()
        arities = [0] * m
        arities[k] = alphabet[choice]
        before = state
        for i in reversed(range(k)):
            options = [(float(_api._checked_log_sum(self._row(self.forward_max, i)[n - self.low[i]],
                                               self.log_probs[i, j])), n, a)
                       for j, a in enumerate(alphabet)
                       for n in (before + 1 - a,) if max(1, self.low[i]) <= n <= self.high[i]]
            _, before, arities[i] = max(options, key=itemgetter(0))
        after = state - 1 + alphabet[choice]
        for i in range(k + 1, m):
            options = [(float(_api._checked_log_sum(self.log_probs[i, j],
                                               self._row(self.backward_max, i + 1)[n - self.low[i + 1]])), n, a)
                       for j, a in enumerate(alphabet)
                       for n in (after - 1 + a,) if after >= 1 and self.low[i + 1] <= n <= self.high[i + 1]]
            _, after, arities[i] = max(options, key=itemgetter(0))
        return log_x, tuple(arities)

    def _keep(self, k: int, row: np.ndarray) -> None:
        self.log_probs[k] = row
        self.ahead = min(self.ahead, k)
        self.behind = max(self.behind, k + 1)


class CertifiedSplitReference(CertifiedSplit, decided=("normalizer", "result")):
    """``CertifiedSplit`` with its band and its tail at hand."""

    changes = 0
    rebuilds = 0
    log_upper: float | None = None

    def _open(self) -> None:
        self.log_probs = np.asarray(self.log_probs)
        self._validate(memoryview(np.ascontiguousarray(self.log_probs)))
        self.reference = np.argmax(self.log_probs, axis=1)
        self.centre = tuple(accumulate((int(self.alphabet[j]) - 1 for j in self.reference), initial=1))
        self.arity_bound = int(max(self.alphabet))
        self.cover_half = max(max(c, len(self.log_probs) - k - c)
                              for k, c in enumerate(self.centre))
        self._tail_summary: tuple[float, float] | None = _api._tail_mass_summary(self.log_probs, self.reference)
        log_off, log_factor = self._tail_summary
        self.changes = _api._initial_band_changes(log_off, self.slack, len(self.log_probs), log_factor)
        self.split = self._build()

    def _build(self) -> SplitReference:
        return SplitReference(self.log_probs, self.alphabet, self.centre, self.arity_bound * (self.changes - 1))

    def _certify(self, k: int, scores: tuple[float, float] | None,
                 maximum: bool) -> tuple[float, int] | None:
        """Certify the normalizer, optionally requiring a global maximum."""
        self.log_upper = None
        half = self.arity_bound * (self.changes - 1)
        # The band only widens, so a full band has no tail to summarize.
        if half >= self.cover_half or self.changes > len(self.log_probs):
            log_off, log_factor = -math.inf, 0.0
        else:
            if self._tail_summary is None:
                self._tail_summary = _api._tail_mass_summary(self.log_probs, self.reference)
            log_off, log_factor = self._tail_summary
        while True:
            half = self.arity_bound * (self.changes - 1)
            if half >= self.cover_half or self.changes > len(self.log_probs):
                self._tail_summary = None
                log_tail = -math.inf
            else:
                log_tail = _api._band_log_tail(log_off, self.changes, log_factor)
            log_z, log_x = (scores if scores is not None else
                            self.split.scores(k, self.log_probs[k]))
            if (math.isfinite(log_z) and log_tail <= math.log(self.slack) + log_z
                    and (not maximum or log_x >= log_tail)):
                upper = float(np.logaddexp(log_z, log_tail))
                self.log_upper = upper
                return log_x, half
            if log_tail == -math.inf:
                return None
            self.changes += 1
            self.rebuilds += 1
            self.split = self._build()
            scores = None

    def normalizer(self, k: int = 0) -> float | None:
        self._certify(k, None, maximum=False)
        return self.log_upper

    def result(self, k: int = 0) -> _api.Banded | None:
        return self._result(k, None)

    def _result(self, k: int, scores: tuple[float, float] | None) -> _api.Banded | None:
        certified = self._certify(k, scores, maximum=True)
        if certified is None:
            return None
        log_x, half = certified
        _, arities = self.split.best(k)
        assert self.log_upper is not None
        risk = _api.risk_from_log_weight(log_x, self.log_upper)
        if risk == 0.0:
            risk = _api._format_sequence_risk(self.log_probs, self.alphabet, arities)
        return _api.Banded(arities, risk, True, self.changes, 2 * half + 1)

    def sequence_risk(self, arities: Sequence[int]) -> float:
        if len(arities) != len(self.log_probs) or not _api._valid_arities(arities):
            raise ValueError("sequence must be a complete prefix term of matching length")
        if _api.parse(arities) is None or any(a not in self.alphabet for a in arities):
            raise ValueError("sequence must be accepted by the arity alphabet")
        weight = _api.sequence_log_weight(self.log_probs, self.alphabet, arities)
        if self.log_upper is None:
            raise ValueError("requires a successful result for the current rows")
        risk = _api.risk_from_log_weight(weight, self.log_upper)
        return (_api._format_sequence_risk(self.log_probs, self.alphabet, arities)
                if risk == 0.0 else risk)

    def _replace(self, k: int, row: np.ndarray) -> tuple[float, float]:
        """Replace one row and retain the reference and band."""
        row = np.asarray(row, dtype=np.float64)
        if row.shape != (len(self.alphabet),):
            raise ValueError("row width must match the alphabet")
        self._validate(memoryview(np.ascontiguousarray(row)))
        scores = self.split.climb(k, row)
        self.log_probs[k] = row
        self._tail_summary = None
        self.log_upper = None
        return scores

    def climb(self, k: int, row: np.ndarray) -> _api.Banded | None:
        return self._result(k, self._replace(k, row))

    def climb_normalizer(self, k: int, row: np.ndarray) -> float | None:
        self._certify(k, self._replace(k, row), maximum=False)
        return self.log_upper
