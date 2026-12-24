"""Weighted arity automata, structural priors and held-out evidence selection (§27)."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np

from nca.held import Held
from nca.priors.symbols import (
    _integer_symbols as _integer_symbols,
    _dense_alphabet_needed as _dense_alphabet_needed,
    _dense_native_alphabet as _dense_native_alphabet,
    _native_alphabet as _native_alphabet,
    _native_symbol_pair as _native_symbol_pair,
    _native_decoded_symbols as _native_decoded_symbols,
)
from nca.priors.arithmetic import (
    risk_from_log_weight as risk_from_log_weight,
    risk_from_partition as risk_from_partition,
    _kernel as _kernel,
    _PartitionArithmeticError as _PartitionArithmeticError,
    _WeightArithmeticError as _WeightArithmeticError,
    _MarginalPrecisionError as _MarginalPrecisionError,
    _native_refusal as _native_refusal,
)


@dataclass(frozen=True)
class ArityPrior(Held, decided=("decode", "log_normalizer", "partition", "supports")):
    """Weighted deterministic arity automaton (§27).

    Missing transitions are -1. Log edge and final weights may be -inf.
    Priors over terms must incorporate the format constraint in their automaton.
    Arrays use immutable backing storage so decoded risks retain their prior.
    """

    alphabet: tuple[int, ...]
    transitions: np.ndarray
    log_weights: np.ndarray
    log_final: np.ndarray
    start: int = 0

    def __post_init__(self) -> None:
        alphabet = tuple(self.alphabet)
        transitions = np.array(self.transitions, copy=True)
        weights = np.array(self.log_weights, dtype=np.float64, copy=True)
        final = np.array(self.log_final, dtype=np.float64, copy=True)
        if (not alphabet or len(set(alphabet)) != len(alphabet)
                or any(not isinstance(a, (int, np.integer)) or a < 0 for a in alphabet)
                or final.ndim != 1 or not len(final)
                or transitions.shape != (len(final), len(alphabet))
                or not np.issubdtype(transitions.dtype, np.integer)
                or weights.shape != transitions.shape
                or not isinstance(self.start, (int, np.integer))
                or not 0 <= self.start < len(final)
                or np.any(transitions < -1) or np.any(transitions >= len(final))
                or np.any(np.isnan(weights)) or np.any(np.isposinf(weights))
                or np.any(np.isnan(final)) or np.any(np.isposinf(final))):
            raise ValueError("invalid weighted arity automaton")
        object.__setattr__(self, "alphabet", alphabet)
        for name, array in (("transitions", transitions.astype(np.int64)),
                            ("log_weights", weights), ("log_final", final)):
            frozen = np.frombuffer(array.tobytes(order="C"), dtype=array.dtype).reshape(array.shape)
            object.__setattr__(self, name, frozen)

    def __setstate__(self, state: dict[str, Any]) -> None:
        if self.__dict__:
            raise TypeError("cannot restore state into an initialized prior")
        for name, value in state.items():
            object.__setattr__(self, name, value)
        self.__post_init__()

    def _tables(self) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, int]:
        """The automaton as native calls take it."""
        return (_native_alphabet(self.alphabet), self.transitions.reshape(-1), self.log_weights.reshape(-1),
                self.log_final, int(self.start))

    def log_weight(self, arities: Sequence[int]) -> float:
        """Log prior weight, or -inf for a forbidden sequence."""
        if not _integer_symbols(arities):
            raise ValueError("selected symbols must be integers")
        alphabet, selected = _native_symbol_pair(self.alphabet, arities)
        result = float(_kernel().prior_log_weight(alphabet, self.transitions.reshape(-1), self.log_weights.reshape(-1),
                                                  self.log_final, int(self.start), selected))
        if math.isnan(result) or result == math.inf:
            raise _WeightArithmeticError("prior log weight arithmetic is not finite or loses precision")
        return result

    def log_evidence(self, log_posteriors: np.ndarray, log_base: np.ndarray) -> float:
        """Relative log evidence Z(q)/Z(base) for a base-prior tilt (§27.5).

        Rows must be normalized probabilities from the same observation model.
        Candidate priors must share the same base and posterior rows. This is
        evidence relative to the common observation marginal, not a risk bound.
        """
        posterior = np.asarray(log_posteriors, dtype=np.float64)
        base = np.asarray(log_base, dtype=np.float64)
        if (posterior.ndim != 2 or posterior.shape != base.shape
                or posterior.shape[1] != len(self.alphabet)):
            raise ValueError("requires matching posterior and base rows")
        try:
            return _kernel().prior_evidence(np.ascontiguousarray(posterior).reshape(-1), np.ascontiguousarray(base).reshape(-1),
                                            *self._tables())
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior normalizer",
                                  Malformed="evidence rows must be normalized log probabilities, "
                                            "with posterior support within the base's",
                                  NoMass="candidate prior has zero mass under the base") from None

    def _rows(self, log_probs: np.ndarray) -> np.ndarray:
        rows = np.asarray(log_probs, dtype=np.float64)
        if rows.ndim != 2 or rows.shape[1] != len(self.alphabet):
            raise ValueError("requires finite or -inf log weights over the prior alphabet")
        if not _kernel().valid_log_weights(np.ascontiguousarray(rows).reshape(-1)):
            raise ValueError("requires finite or -inf log weights over the prior alphabet")
        return rows

    def supports(self, log_probs: np.ndarray) -> bool:
        """Whether some accepted sequence has positive weight under the rows,
        decided by reachability alone, without adding or multiplying weights."""
        rows = self._rows(log_probs)
        return _kernel().prior_supports(np.ascontiguousarray(rows).reshape(-1), *self._tables())

    def log_normalizer(self, log_probs: np.ndarray) -> float:
        """Total accepted log weight."""
        rows = self._rows(log_probs)
        if not len(rows):
            return float(self.log_final[self.start])
        result = _kernel().prior_normalizer(np.ascontiguousarray(rows).reshape(-1), *self._tables())
        if math.isnan(result) or result == math.inf:
            raise ValueError("prior normalizer arithmetic is not finite")
        return result

    def _chosen(self, log_probs: np.ndarray,
                selected: Sequence[int]) -> tuple[np.ndarray, tuple[int, ...], np.ndarray]:
        """The rows and the chosen sequence, as given and as an array, once they fit each other."""
        rows, selected = self._rows(log_probs), tuple(selected)
        if len(selected) != len(rows):
            raise ValueError("selected sequence must match the number of rows")
        values = np.asarray(selected)
        if not _integer_symbols(selected, values=values):
            raise ValueError("selected symbols must be integers")
        return rows, selected, values

    def partition(self, log_probs: np.ndarray, selected: Sequence[int]) -> tuple[float, float]:
        """Log weights of the selected sequence and all other sequences."""
        rows, selected, values = self._chosen(log_probs, selected)
        alphabet, encoded = _native_symbol_pair(self.alphabet, selected, values=values)
        try:
            weights = _kernel().prior_partition(np.ascontiguousarray(rows).reshape(-1), alphabet, *self._tables()[1:], encoded)
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior", Overflow="prior normalizer arithmetic is not finite") from None
        return weights["chosen"], weights["others"]

    def sequence_risk(self, log_probs: np.ndarray, selected: Sequence[int]) -> float:
        """Selected-sequence risk, with a checked common-weight rescaling retry."""
        rows, selected, values = self._chosen(log_probs, selected)
        alphabet, encoded = _native_symbol_pair(self.alphabet, selected, values=values)
        try:
            return _kernel().prior_risk(np.ascontiguousarray(rows).reshape(-1), alphabet, *self._tables()[1:], encoded)
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior", Overflow="prior normalizer arithmetic is not finite",
                                  NoMass="sequence risk requires positive total mass") from None

    def best(self, log_probs: np.ndarray) -> tuple[int, ...] | None:
        """Maximum-weight sequence without computing sums or marginals (§27.2–3)."""
        rows = self._rows(log_probs)
        selected = np.empty(len(rows), dtype=np.int64)
        try:
            found = _kernel().prior_best(np.ascontiguousarray(rows).reshape(-1), *self._tables(), selected)
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior maximum",
                                  Overflow="prior normalizer arithmetic is not finite") from None
        return _native_decoded_symbols(self.alphabet, selected.tolist()) if found else None

    def decode(self, log_probs: np.ndarray) -> Decoded | None:
        """Sum, maximize and marginalize reading weight times prior weight."""
        rows = self._rows(log_probs)
        symbols, marginals = np.empty(len(rows), dtype=np.int64), np.empty(rows.shape)
        try:
            log_z = _kernel().decode_prior(np.ascontiguousarray(rows).reshape(-1), *self._tables(), symbols,
                                           marginals.reshape(-1))
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior decoding",
                                  Overflow="prior normalizer arithmetic is not finite") from None
        return (None if log_z is None else
                Decoded(_native_decoded_symbols(self.alphabet, symbols.tolist()), log_z, marginals, self))


def tilt_prior(prior: ArityPrior, log_factors: Sequence[float]) -> ArityPrior:
    """Multiply each symbol's edge weights by a positive factor (§27.13).

    Factors follow the prior alphabet. Finite log factors preserve support;
    they do not fit parameters or imply a calibrated observation model.
    """
    factors = np.asarray(log_factors, dtype=np.float64)
    if factors.shape != (len(prior.alphabet),) or not np.all(np.isfinite(factors)):
        raise ValueError("requires one finite log factor per prior symbol")
    weights = np.empty_like(prior.log_weights)
    try:
        _kernel().tilt_weights(prior.log_weights.reshape(-1), np.ascontiguousarray(factors), weights.reshape(-1))
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "tilt", Overflow="tilted edge weights overflow",
                              Partition="tilted edge weights lose precision") from None
    return ArityPrior(prior.alphabet, prior.transitions, weights, prior.log_final, prior.start)


from nca.priors.factories import (
    format_prior as format_prior,
    complete_prior as complete_prior,
    height_prior as height_prior,
)


from nca.priors.decoding import (
    _native_format_symbols as _native_format_symbols,
    sequence_log_weight as sequence_log_weight,
    format_sequence_risk as format_sequence_risk,
    Decoded as Decoded,
)

from nca.priors.selection import (
    PriorSelection as PriorSelection,
    select_prior as select_prior,
)
