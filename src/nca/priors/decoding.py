"""Posterior decoding and checked sequence risks."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import math
import numpy as np
from nca.priors import ArityPrior
from nca.priors.arithmetic import (
    _MarginalPrecisionError, _WeightArithmeticError, _kernel, _native_refusal, risk_from_log_weight,
)
from nca.priors.symbols import _integer_symbols, _native_symbol_pair


def _native_format_symbols(symbols: Sequence[int], length: int) -> np.ndarray:
    """Map arities that cannot fit a complete prefix to an unreachable sentinel."""
    if len(symbols) >= 32:
        values = np.asarray(symbols)
        if values.dtype.kind == "i":
            result = np.array(values, dtype=np.int64, order="C", copy=True)
            _kernel().clamp_format_symbols(result, length)
            return result
        if values.dtype.kind == "u":
            # Values with the high bit set exceed any representable sequence length.
            result = np.array(values, dtype=np.uint64, order="C", copy=True).view(np.int64)
            _kernel().clamp_unsigned_format_symbols(result, length)
            return result
    return np.fromiter((max(-1, min(int(a), length)) for a in symbols),
                       dtype=np.int64, count=len(symbols))


def sequence_log_weight(log_probs: np.ndarray, alphabet: Sequence[int],
                        selected: Sequence[int]) -> float:
    """Log product of selected weights; reject detected arithmetic loss (§21.5)."""
    if log_probs.shape != (len(selected), len(alphabet)):
        raise ValueError("weights must have one row per selected symbol and one column per class")
    if not _integer_symbols(alphabet) or not _integer_symbols(selected):
        raise ValueError("alphabet and selected symbols must be integers")
    rows = np.ascontiguousarray(log_probs, dtype=np.float64)
    if not _kernel().valid_log_weights(rows.reshape(-1)):
        raise ValueError("weights must be finite or negative infinity")
    symbols, encoded = _native_symbol_pair(tuple(alphabet), selected)
    result = float(_kernel().sequence_log_weight(rows.reshape(-1), symbols, encoded))
    if math.isnan(result) or result == math.inf:
        raise _WeightArithmeticError("sequence log weight arithmetic is not finite or loses precision")
    return result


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
    # An arity no term of this length can hold may be cut, but not to one of the automaton's own 0, 1 and 2.
    limit = max(len(rows), 3)
    try:
        return _kernel().terms_risk(np.ascontiguousarray(rows).reshape(-1), _native_format_symbols(alphabet, limit),
                                    _native_format_symbols(selected, limit))
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "format" if any(a > 2 for a in alphabet) else "prior",
                              Overflow="prior normalizer arithmetic is not finite",
                              NoMass="sequence risk requires positive total mass") from None


@dataclass(frozen=True)
class Decoded:
    """Maximum-weight accepted arity sequence, log normalizer and marginals.

    Acceptance is the prefix format by default, or the supplied prior automaton.
    Posterior weights include the prior when present.
    Marginal rows are checked for finite nonnegative values and approximate
    unit sum; this check does not certify their numerical accuracy.
    """

    arities: tuple[int, ...]
    log_z: float
    marginals: np.ndarray
    prior: ArityPrior | None = None

    def __post_init__(self) -> None:
        if (self.marginals.ndim != 2 or self.marginals.shape[0] != len(self.arities)
                or (self.prior is not None and self.marginals.shape[1] != len(self.prior.alphabet))):
            raise ValueError("decoder marginal shape must match the sequence and prior alphabet")
        # This detects gross numerical loss; it is not a roundoff certificate.
        if self.arities and not _kernel().posterior_rows_valid(
                np.ascontiguousarray(self.marginals, dtype=np.float64).ravel(), self.marginals.shape[1]):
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
        weight = _kernel().log_product(reading, prior_weight)
        if not math.isfinite(weight):
            raise _WeightArithmeticError("decoded log weight arithmetic is not finite or loses precision")
        return weight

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
