"""Selected and alternative weights under an immutable prior automaton, summed anew only from the first change."""

from __future__ import annotations

from numbers import Integral
from typing import Any

import numpy as np

from nca import native
from nca.priors import ArityPrior, _integer_symbols, _native_symbol_pair


class PartitionCursor:
    """A kernel's sums before each position of a reading, reused up to the first position that changed.

    A reading whose sums and rows would need more than ``max_cache_bytes`` is summed in full and lets go what was
    kept; pass ``None`` for no limit. ``last_start`` is the position from which the last answer was summed.
    """

    def __init__(self, prior: ArityPrior, max_cache_bytes: int | None = 64 * 1024 * 1024) -> None:
        if max_cache_bytes is not None and (isinstance(max_cache_bytes, bool)
                                            or not isinstance(max_cache_bytes, Integral)
                                            or max_cache_bytes < 0):
            raise ValueError("max_cache_bytes must be a nonnegative integer or None")
        self._prior = prior
        self._max_cache_bytes = None if max_cache_bytes is None else int(max_cache_bytes)
        self._kernel = native.required("partition")
        self._alphabet: np.ndarray | None = None
        self._kept: Any = None
        self.last_start = 0

    @property
    def prior(self) -> ArityPrior:
        return self._prior

    @property
    def max_cache_bytes(self) -> int | None:
        return self._max_cache_bytes

    def partition(self, log_probs: np.ndarray, selected: tuple[int, ...]) -> tuple[float, float]:
        rows, prior = self.prior._rows(log_probs), self.prior
        selected = tuple(selected)
        if len(selected) != len(rows):
            raise ValueError("selected sequence must match the number of rows")
        values = np.asarray(selected)
        if not _integer_symbols(selected, values=values):
            raise ValueError("selected symbols must be integers")
        needed = (len(rows) + 1) * (len(prior.log_final) * 8 + 32) + (rows.size + len(rows)) * 8
        if self.max_cache_bytes is not None and needed > self.max_cache_bytes:
            self._alphabet = self._kept = None
            return prior.partition(rows, selected)
        alphabet, chosen = _native_symbol_pair(prior.alphabet, selected, values=values)
        if alphabet is not self._alphabet:
            self._kept = self._kernel.kept_partition(alphabet, *prior._tables()[1:])
            self._alphabet = alphabet
        weights = np.empty(2)
        try:
            self.last_start = self._kernel.split(self._kept, np.ascontiguousarray(rows).reshape(-1), chosen, weights)
        except self._kernel.DecodingError as error:
            raise ValueError("prior partition arithmetic is not finite or loses precision") from error
        return float(weights[0]), float(weights[1])
