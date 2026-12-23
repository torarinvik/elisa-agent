"""Posterior decoding and checked sequence risks."""

from __future__ import annotations

import math
from collections.abc import Sequence

import numpy as np

import nca.priors
from nca.priors import (_integer_symbols, _MarginalPrecisionError, _PartitionArithmeticError, _WeightArithmeticError)
from reference.priors import format_prior
from reference.priors.arithmetic import (_center_log_rows, _partition_log_add, _partition_log_product,
                                         risk_from_log_weight, risk_from_partition)


def sequence_log_weight(log_probs: np.ndarray, alphabet: Sequence[int],
                        selected: Sequence[int]) -> float:
    """Log product of selected weights; reject detected arithmetic loss (§21.5)."""
    if log_probs.shape != (len(selected), len(alphabet)):
        raise ValueError("weights must have one row per selected symbol and one column per class")
    if not _integer_symbols(alphabet) or not _integer_symbols(selected):
        raise ValueError("alphabet and selected symbols must be integers")
    rows = np.ascontiguousarray(log_probs, dtype=np.float64)
    if np.any(np.isnan(rows)) or np.any(np.isposinf(rows)):
        raise ValueError("weights must be finite or negative infinity")
    symbols = tuple(alphabet)
    total, failed = 0.0, False
    for k, symbol in enumerate(selected):
        try:
            column = symbols.index(symbol)
        except ValueError:
            return -math.inf
        reading = float(rows[k, column])
        if reading == -math.inf:
            return -math.inf
        if not failed:
            try:
                total = _partition_log_product(total, reading, "sequence log weight")
            except _PartitionArithmeticError:
                failed = True
    if failed:
        raise _WeightArithmeticError("sequence log weight arithmetic is not finite or loses precision")
    return total


def _generic_format_sequence_risk(rows: np.ndarray, alphabet: Sequence[int], selected: Sequence[int]) -> float:
    """Format risk with a checked rescaling retry after arithmetic failure."""
    try:
        return _generic_format_sequence_risk_once(rows, alphabet, selected)
    except _PartitionArithmeticError as failure:
        centered = _center_log_rows(rows)
        if centered is None:
            raise
        try:
            return _generic_format_sequence_risk_once(centered, alphabet, selected)
        except _PartitionArithmeticError:
            raise failure from None


def _generic_format_sequence_risk_once(rows: np.ndarray, alphabet: Sequence[int], selected: Sequence[int]) -> float:
    """Exact model risk with selected and alternative paths summed separately."""
    m = len(rows)
    alternatives = np.full(m + 2, -np.inf)
    matched, state = 0.0, 1
    for k in range(m):
        following = np.full(m + 2, -np.inf)
        for n in range(1, m - k + 1):
            for j, value in enumerate(alphabet):
                arity = int(value)
                target = n - 1 + arity
                if target > m - k - 1:
                    continue
                reading = float(rows[k, j])
                if alternatives[n] != -math.inf and reading != -math.inf:
                    through = _partition_log_product(float(alternatives[n]), reading, "format")
                    following[target] = _partition_log_add(float(following[target]), through, "format")
                if n == state and arity != selected[k] and matched != -math.inf and reading != -math.inf:
                    through = _partition_log_product(matched, reading, "format")
                    following[target] = _partition_log_add(float(following[target]), through, "format")
        column = next((j for j, value in enumerate(alphabet) if value == selected[k]), None)
        if column is None or state < 1 or state - 1 + int(selected[k]) > m - k - 1:
            matched = -math.inf
        else:
            reading = float(rows[k, column])
            if matched != -math.inf and reading != -math.inf:
                matched = _partition_log_product(matched, reading, "format")
            else:
                matched = -math.inf
            state += int(selected[k]) - 1
        alternatives = following
    return risk_from_partition(matched if state == 0 else -math.inf, float(alternatives[0]))


def format_sequence_risk(log_probs: np.ndarray, alphabet: Sequence[int],
                         selected: Sequence[int]) -> float:
    """Risk of an arity sequence under the complete prefix format."""
    alphabet = tuple(alphabet)
    if (not alphabet or len(set(alphabet)) != len(alphabet)
            or any(not isinstance(a, (int, np.integer)) or a < 0 for a in alphabet)):
        raise ValueError("format risk requires distinct nonnegative arities")
    rows = np.asarray(log_probs, dtype=np.float64)
    if (rows.ndim != 2 or rows.shape[1] != len(alphabet) or not len(rows)
            or len(selected) != len(rows) or np.any(np.isnan(rows)) or np.any(np.isposinf(rows))):
        raise ValueError("format risk requires nonempty rows over the alphabet")
    if not _integer_symbols(selected):
        raise ValueError("selected symbols must be integers")
    if any(a > 2 for a in alphabet):
        return _generic_format_sequence_risk(rows, alphabet, selected)
    if alphabet != (0, 1, 2):
        canonical = np.full((len(rows), 3), -np.inf)
        for column, arity in enumerate(alphabet):
            canonical[:, arity] = rows[:, column]
        rows = canonical
    return format_prior(len(rows)).sequence_risk(rows, selected)


class Decoded(nca.priors.Decoded):
    """The package's decoded sequence, whose marginals are checked and whose risks are taken here."""

    def __post_init__(self) -> None:
        if (self.marginals.ndim != 2 or self.marginals.shape[0] != len(self.arities)
                or (self.prior is not None and self.marginals.shape[1] != len(self.prior.alphabet))):
            raise ValueError("decoder marginal shape must match the sequence and prior alphabet")
        with np.errstate(over="ignore", invalid="ignore"):
            totals = self.marginals.sum(axis=1)
        if not (np.all(np.isfinite(self.marginals)) and np.all(self.marginals >= 0)
                and np.allclose(totals, 1.0, rtol=1e-8, atol=1e-10)):
            raise _MarginalPrecisionError("decoder marginals are not normalized; numerical precision was lost")

    def log_weight(self, log_probs: np.ndarray, alphabet: Sequence[int],
                   arities: Sequence[int]) -> float:
        """Log weight of a sequence under readings and the optional prior."""
        if self.prior is not None and tuple(alphabet) != self.prior.alphabet:
            raise ValueError("alphabet must match the decoded prior")
        try:
            reading = sequence_log_weight(log_probs, alphabet, arities)
        except _WeightArithmeticError:
            if self.prior is not None and self.prior.log_weight(arities) == -math.inf:
                return -math.inf
            raise
        if self.prior is None or reading == -math.inf:
            return reading
        prior_weight = self.prior.log_weight(arities)
        if prior_weight == -math.inf:
            return -math.inf
        try:
            return _partition_log_product(reading, prior_weight, "decoded log weight")
        except _PartitionArithmeticError as exc:
            raise _WeightArithmeticError(
                "decoded log weight arithmetic is not finite or loses precision"
            ) from exc

    def risk(self, log_probs: np.ndarray, alphabet: Sequence[int],
             arities: Sequence[int] | None = None) -> float:
        """Posterior probability that the true sequence differs from
        ``arities`` (default: the decoded one), ``1 − weight / Z``."""
        chosen = self.arities if arities is None else arities
        if self.prior is not None:
            if tuple(alphabet) != self.prior.alphabet:
                raise ValueError("alphabet must match the decoded prior")
            return self.prior.sequence_risk(log_probs, chosen)
        symbols = tuple(alphabet)
        if symbols and len(set(symbols)) == len(symbols) and all(
                isinstance(a, (int, np.integer)) and a >= 0 for a in symbols):
            return format_sequence_risk(log_probs, symbols, chosen)
        return risk_from_log_weight(self.log_weight(log_probs, symbols, chosen), self.log_z)
