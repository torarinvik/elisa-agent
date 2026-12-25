"""Weighted arity automata, structural priors and held-out evidence selection (§27)."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

from nca.buffers import doubles, finite, flat, kept, room, wholes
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


Rows = Any
"""Log weights in rows, one for each symbol read: anything that ``nca.buffers.doubles`` takes."""


@dataclass(frozen=True)
class ArityPrior(Held, decided=("decode", "log_normalizer", "partition", "supports")):
    """Weighted deterministic arity automaton (§27).

    Missing transitions are -1. Log edge and final weights may be -inf.
    Priors over terms must incorporate the format constraint in their automaton.
    Tables may be given as any rows of numbers, and are kept as memoryviews that nobody can change.
    """

    alphabet: tuple[int, ...]
    transitions: memoryview
    log_weights: memoryview
    log_final: memoryview
    start: int = 0

    def __post_init__(self) -> None:
        alphabet = tuple(self.alphabet)
        try:
            transitions, weights, final = wholes(self.transitions), doubles(self.log_weights), doubles(self.log_final)
        except (TypeError, ValueError, OverflowError) as error:
            raise ValueError("invalid weighted arity automaton") from error
        if (not alphabet or len(set(alphabet)) != len(alphabet)
                or not _integer_symbols(alphabet) or any(a < 0 for a in alphabet)
                or final.ndim != 1 or not len(final)
                or transitions.shape != (len(final), len(alphabet)) or weights.shape != transitions.shape
                or not _integer_symbols((self.start,)) or not 0 <= self.start < len(final)
                or not _kernel().leads_to_states(flat(transitions), len(final))
                or not _kernel().valid_log_weights(flat(weights)) or not _kernel().valid_log_weights(final)):
            raise ValueError("invalid weighted arity automaton")
        object.__setattr__(self, "alphabet", alphabet)
        for name, table in (("transitions", transitions), ("log_weights", weights), ("log_final", final)):
            object.__setattr__(self, name, kept(table))

    def __getstate__(self) -> dict[str, Any]:
        return {**vars(self), "transitions": self.transitions.tolist(), "log_weights": self.log_weights.tolist(),
                "log_final": self.log_final.tolist()}

    def __setstate__(self, state: dict[str, Any]) -> None:
        if self.__dict__:
            raise TypeError("cannot restore state into an initialized prior")
        for name, value in state.items():
            object.__setattr__(self, name, value)
        self.__post_init__()

    def _tables(self) -> tuple[memoryview, memoryview, memoryview, memoryview, int]:
        """The automaton as native calls take it."""
        return (_native_alphabet(self.alphabet), flat(self.transitions), flat(self.log_weights),
                self.log_final, int(self.start))

    def log_weight(self, arities: Sequence[int]) -> float:
        """Log prior weight, or -inf for a forbidden sequence."""
        if not _integer_symbols(arities):
            raise ValueError("selected symbols must be integers")
        alphabet, selected = _native_symbol_pair(self.alphabet, arities)
        result = float(_kernel().prior_log_weight(alphabet, flat(self.transitions), flat(self.log_weights),
                                                  self.log_final, int(self.start), selected))
        if math.isnan(result) or result == math.inf:
            raise _WeightArithmeticError("prior log weight arithmetic is not finite or loses precision")
        return result

    def log_evidence(self, log_posteriors: Rows, log_base: Rows) -> float:
        """Relative log evidence Z(q)/Z(base) for a base-prior tilt (§27.5).

        Rows must be normalized probabilities from the same observation model.
        Candidate priors must share the same base and posterior rows. This is
        evidence relative to the common observation marginal, not a risk bound.
        """
        posterior, base = doubles(log_posteriors), doubles(log_base)
        if (posterior.ndim != 2 or posterior.shape != base.shape
                or posterior.shape[1] != len(self.alphabet)):
            raise ValueError("requires matching posterior and base rows")
        try:
            return _kernel().prior_evidence(flat(posterior), flat(base),
                                            *self._tables())
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior normalizer",
                                  Malformed="evidence rows must be normalized log probabilities, "
                                            "with posterior support within the base's",
                                  NoMass="candidate prior has zero mass under the base") from None

    def _rows(self, log_probs: Rows) -> memoryview:
        rows = doubles(log_probs)
        if rows.ndim != 2 or rows.shape[1] != len(self.alphabet):
            raise ValueError("requires finite or -inf log weights over the prior alphabet")
        if not _kernel().valid_log_weights(flat(rows)):
            raise ValueError("requires finite or -inf log weights over the prior alphabet")
        return rows

    def supports(self, log_probs: Rows) -> bool:
        """Whether some accepted sequence has positive weight under the rows,
        decided by reachability alone, without adding or multiplying weights."""
        rows = self._rows(log_probs)
        return _kernel().prior_supports(flat(rows), *self._tables())

    def log_normalizer(self, log_probs: Rows) -> float:
        """Total accepted log weight."""
        rows = self._rows(log_probs)
        if not len(rows):
            return float(self.log_final[self.start])
        result = _kernel().prior_normalizer(flat(rows), *self._tables())
        if math.isnan(result) or result == math.inf:
            raise ValueError("prior normalizer arithmetic is not finite")
        return result

    def _chosen(self, log_probs: Rows, selected: Sequence[int]) -> tuple[memoryview, tuple[int, ...]]:
        """The rows and the chosen sequence, once they fit each other."""
        rows, selected = self._rows(log_probs), tuple(selected)
        if len(selected) != len(rows):
            raise ValueError("selected sequence must match the number of rows")
        if not _integer_symbols(selected):
            raise ValueError("selected symbols must be integers")
        return rows, selected

    def partition(self, log_probs: Rows, selected: Sequence[int]) -> tuple[float, float]:
        """Log weights of the selected sequence and all other sequences."""
        rows, selected = self._chosen(log_probs, selected)
        alphabet, encoded = _native_symbol_pair(self.alphabet, selected)
        try:
            weights = _kernel().prior_partition(flat(rows), alphabet, *self._tables()[1:], encoded)
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior", Overflow="prior normalizer arithmetic is not finite") from None
        return weights["chosen"], weights["others"]

    def sequence_risk(self, log_probs: Rows, selected: Sequence[int]) -> float:
        """Selected-sequence risk, with a checked common-weight rescaling retry."""
        rows, selected = self._chosen(log_probs, selected)
        alphabet, encoded = _native_symbol_pair(self.alphabet, selected)
        try:
            return _kernel().prior_risk(flat(rows), alphabet, *self._tables()[1:], encoded)
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior", Overflow="prior normalizer arithmetic is not finite",
                                  NoMass="sequence risk requires positive total mass") from None

    def best(self, log_probs: Rows) -> tuple[int, ...] | None:
        """Maximum-weight sequence without computing sums or marginals (§27.2–3)."""
        rows = self._rows(log_probs)
        selected = room("q", len(rows))
        try:
            found = _kernel().prior_best(flat(rows), *self._tables(), selected)
        except _kernel().DecodingError as error:
            raise _native_refusal(error, "prior maximum",
                                  Overflow="prior normalizer arithmetic is not finite") from None
        return _native_decoded_symbols(self.alphabet, selected.tolist()) if found else None

    def decode(self, log_probs: Rows) -> Decoded | None:
        """Sum, maximize and marginalize reading weight times prior weight."""
        rows = self._rows(log_probs)
        symbols, marginals = room("q", len(rows)), room("d", *rows.shape)
        try:
            log_z = _kernel().decode_prior(flat(rows), *self._tables(), symbols,
                                           flat(marginals))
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
    factors = doubles(log_factors)
    if factors.shape != (len(prior.alphabet),) or not finite(factors):
        raise ValueError("requires one finite log factor per prior symbol")
    weights = room("d", *prior.log_weights.shape)
    try:
        _kernel().tilt_weights(flat(prior.log_weights), factors, flat(weights))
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
