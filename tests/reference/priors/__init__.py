"""Weighted arity automata, structural priors and held-out evidence selection in Python (§27)."""

from __future__ import annotations

import math
from collections.abc import Sequence
from itertools import chain, repeat

import numpy as np

import nca.priors
from nca.priors import (
    PriorSelection as PriorSelection,
    _integer_symbols as _integer_symbols,
    _MarginalPrecisionError as _MarginalPrecisionError,
    _PartitionArithmeticError as _PartitionArithmeticError,
    _WeightArithmeticError as _WeightArithmeticError,
)
from reference.priors import passes
from reference.priors.arithmetic import (
    _center_log_rows as _center_log_rows,
    _evidence_difference as _evidence_difference,
    _partition_log_add as _partition_log_add,
    _partition_log_product as _partition_log_product,
    _within_score_error as _within_score_error,
    risk_from_log_weight as risk_from_log_weight,
    risk_from_partition as risk_from_partition,
)



def _center_prior(rows: np.ndarray, prior: ArityPrior, *,
                  require_common: bool = True) -> tuple[np.ndarray, ArityPrior, float, float] | None:
    """Remove common row, edge and final weights when their shifts are representable."""
    centered_rows = _center_log_rows(rows)
    edges = np.where(prior.transitions >= 0, prior.log_weights, -math.inf)
    centered_edges = _center_log_rows(edges.reshape(1, -1))
    centered_final = _center_log_rows(prior.log_final.reshape(1, -1))
    if centered_rows is None or centered_edges is None or centered_final is None:
        return None
    edge_offset, final_offset = float(np.max(edges)), float(np.max(prior.log_final))
    if require_common:
        try:
            common = math.fsum(chain((float(x) for x in np.max(rows, axis=1)),
                                     repeat(edge_offset, len(rows)), (final_offset,)))
        except OverflowError:
            return None
        if not math.isfinite(common):
            return None
    centered_prior = ArityPrior(prior.alphabet, prior.transitions, centered_edges.reshape(edges.shape),
                                centered_final.ravel(), prior.start)
    return centered_rows, centered_prior, edge_offset, final_offset


def _evidence_prior(base_rows: np.ndarray, prior: ArityPrior) -> ArityPrior:
    """Use common prior shifts that cancel in a fixed-length evidence ratio."""
    if not len(base_rows):
        return prior
    edge_offset = float(np.max(prior.log_weights, where=prior.transitions >= 0, initial=-math.inf))
    final_offset = float(np.max(prior.log_final))
    # Leave generous binary64 headroom for subtracting the two log normalizers.
    if (math.isfinite(edge_offset) and math.isfinite(final_offset)
            and len(base_rows) * abs(edge_offset) + abs(final_offset) < 16777216.0):
        return prior
    shifted = _center_prior(base_rows, prior, require_common=False)
    if shifted is not None:
        return shifted[1]
    if prior.log_normalizer(base_rows) == -math.inf:
        raise ValueError("candidate prior has zero mass under the base")
    raise ValueError("prior normalizer rescaling is not finite or loses precision")


def _check_evidence_rows(posterior: np.ndarray, base: np.ndarray) -> None:
    for rows in (posterior, base):
        if (np.any(np.isnan(rows)) or np.any(rows > 0)
                or not np.allclose(np.exp(rows).sum(axis=1), 1.0, rtol=0, atol=1e-12)):
            raise ValueError("evidence rows must be normalized log probabilities")
    if np.any(np.isneginf(base) & np.isfinite(posterior)):
        raise ValueError("posterior support must lie within base support")


def _base_normalizer(prior: ArityPrior, base_rows: np.ndarray) -> float:
    """The finite, positive-mass log normalizer of ``prior`` under the base."""
    denominator = prior.log_normalizer(base_rows)
    if denominator == -math.inf:
        raise ValueError("candidate prior has zero mass under the base")
    if not math.isfinite(denominator):
        raise ValueError("candidate base normalizer must be finite")
    return denominator


def _restore_centered_decoded(rows: np.ndarray, decoded: Decoded | None, *,
                              prior: ArityPrior | None = None,
                              edge_offset: float = 0.0, final_offset: float = 0.0) -> Decoded:
    if decoded is None:
        raise _MarginalPrecisionError("centered decoding unexpectedly has no supported path")
    try:
        log_z = math.fsum(chain((float(offset) for offset in np.max(rows, axis=1)),
                                repeat(edge_offset, len(rows)), (final_offset, decoded.log_z)))
    except OverflowError as exc:
        raise _MarginalPrecisionError("restored decoder normalizer is not finite") from exc
    if not math.isfinite(log_z):
        raise _MarginalPrecisionError("restored decoder normalizer is not finite")
    return Decoded(decoded.arities, log_z, decoded.marginals, prior if prior is not None else decoded.prior)


class ArityPrior(nca.priors.ArityPrior, decided=("decode", "log_normalizer", "partition", "supports")):
    """The automaton of the package, whose sums and products are taken here, on arrays of NumPy."""

    def __post_init__(self) -> None:
        super().__post_init__()
        for name in ("transitions", "log_weights", "log_final"):
            object.__setattr__(self, name, np.asarray(getattr(self, name)))

    def _tables(self) -> tuple[memoryview, memoryview, memoryview, memoryview, int]:
        return nca.priors.ArityPrior(self.alphabet, self.transitions, self.log_weights, self.log_final, self.start)._tables()

    def _arrays(self, log_probs: np.ndarray) -> np.ndarray:
        return np.asarray(self._rows(log_probs))

    def log_weight(self, arities: Sequence[int]) -> float:
        """Log prior weight, or -inf for a forbidden sequence."""
        if not _integer_symbols(arities):
            raise ValueError("selected symbols must be integers")
        state, total, failed = self.start, 0.0, False
        for a in arities:
            if a not in self.alphabet:
                return -math.inf
            j = self.alphabet.index(a)
            target = int(self.transitions[state, j])
            if target < 0:
                return -math.inf
            weight = float(self.log_weights[state, j])
            if weight == -math.inf:
                return -math.inf
            if not failed:
                try:
                    total = _partition_log_product(total, weight, "prior log weight")
                except _PartitionArithmeticError:
                    failed = True
            state = target
        final = float(self.log_final[state])
        if final == -math.inf:
            return -math.inf
        if failed:
            raise _WeightArithmeticError("prior log weight arithmetic is not finite or loses precision")
        try:
            return _partition_log_product(total, final, "prior log weight")
        except _PartitionArithmeticError as exc:
            raise _WeightArithmeticError("prior log weight arithmetic is not finite or loses precision") from exc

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
        _check_evidence_rows(posterior, base)
        evidence_prior = _evidence_prior(base, self)
        if np.array_equal(posterior, base):
            # Z(base) / Z(base) = 1 at any normalizer magnitude; only positive
            # mass is needed, and support decides it without arithmetic (§27.8).
            if not self.supports(base):
                raise ValueError("candidate prior has zero mass under the base")
            return 0.0
        return _evidence_difference(evidence_prior.log_normalizer(posterior),
                                    _base_normalizer(evidence_prior, base), posterior, base)

    def supports(self, log_probs: np.ndarray) -> bool:
        """Whether some accepted sequence has positive weight under the rows,
        decided by reachability alone, without adding or multiplying weights."""
        rows = self._arrays(log_probs)
        allowed = (self.transitions >= 0) & (self.log_weights > -math.inf)
        reached = np.zeros(len(self.log_final), dtype=bool)
        reached[self.start] = True
        for row in rows:
            usable = allowed & reached[:, None] & (row > -math.inf)[None, :]
            reached = np.zeros_like(reached)
            reached[self.transitions[usable]] = True
        return bool(np.any(reached & (self.log_final > -math.inf)))

    def log_normalizer(self, log_probs: np.ndarray) -> float:
        """Total accepted log weight."""
        rows = self._arrays(log_probs)
        if not len(rows):
            return float(self.log_final[self.start])
        result = passes.log_normalizer(self, rows)
        if math.isnan(result) or result == math.inf:
            raise ValueError("prior normalizer arithmetic is not finite")
        return result

    def partition(self, log_probs: np.ndarray, selected: Sequence[int]) -> tuple[float, float]:
        """Log weights of the selected sequence and all other sequences."""
        rows, selected = self._chosen(log_probs, selected)
        rows = np.asarray(rows)
        if any(symbol not in self.alphabet for symbol in selected):
            return -math.inf, self.log_normalizer(rows)
        alternatives = np.full(len(self.log_final), -np.inf)
        state, matched = self.start, 0.0
        for k, symbol in enumerate(selected):
            following = np.full_like(alternatives, -np.inf)
            for source in range(len(alternatives)):
                for j, target in enumerate(self.transitions[source]):
                    if target < 0:
                        continue
                    reading, edge = float(rows[k, j]), float(self.log_weights[source, j])
                    if reading == -math.inf or edge == -math.inf:
                        continue
                    previous = float(alternatives[source])
                    same = source == state and matched != -math.inf
                    if previous == -math.inf and (not same or self.alphabet[j] == symbol):
                        continue
                    weight = _partition_log_product(reading, edge, "prior")
                    for prefix in (previous, matched if same and self.alphabet[j] != symbol else -math.inf):
                        if prefix != -math.inf:
                            value = _partition_log_product(prefix, weight, "prior")
                            following[target] = _partition_log_add(float(following[target]), value, "prior")
            if matched != -math.inf:
                j = self.alphabet.index(symbol)
                target = int(self.transitions[state, j])
                reading, edge = float(rows[k, j]), float(self.log_weights[state, j])
                if target < 0 or reading == -math.inf or edge == -math.inf:
                    matched = -math.inf
                else:
                    weight = _partition_log_product(reading, edge, "prior")
                    matched = _partition_log_product(matched, weight, "prior")
                    state = target
            alternatives = following
        chosen = (-math.inf if matched == -math.inf or self.log_final[state] == -math.inf
                  else _partition_log_product(matched, float(self.log_final[state]), "prior"))
        other = -math.inf
        for value, final in zip(alternatives, self.log_final, strict=True):
            if value != -math.inf and final != -math.inf:
                weight = _partition_log_product(float(value), float(final), "prior")
                other = _partition_log_add(other, weight, "prior")
        return chosen, other

    def sequence_risk(self, log_probs: np.ndarray, selected: Sequence[int]) -> float:
        """Selected-sequence risk, with a checked common-weight rescaling retry."""
        selected = tuple(selected)
        try:
            return risk_from_partition(*self.partition(log_probs, selected))
        except _PartitionArithmeticError as failure:
            shifted = _center_prior(self._arrays(log_probs), self, require_common=False)
            if shifted is None:
                raise
            centered, centered_prior, _, _ = shifted
            try:
                return risk_from_partition(*centered_prior.partition(centered, selected))
            except _PartitionArithmeticError:
                raise failure from None

    def best(self, log_probs: np.ndarray) -> tuple[int, ...] | None:
        """Maximum-weight sequence without computing sums or marginals (§27.2–3)."""
        rows = self._arrays(log_probs)
        try:
            decoded = self.decode(rows)
            return None if decoded is None else decoded.arities
        except ValueError:
            pass  # Decoding also refuses where only a share or the total loses precision.
        best = passes.best(self, rows)
        if best is None and (failure := passes.lost(self, rows, "prior maximum")) is not None:
            shifted = _center_prior(rows, self)
            best = None if shifted is None else passes.best(shifted[1], shifted[0])
            if best is None:
                raise failure
        return best

    def decode(self, log_probs: np.ndarray) -> Decoded | None:
        """Sum, maximize and marginalize reading weight times prior weight."""
        rows = self._arrays(log_probs)
        try:
            return self._decode_rows(rows)
        except _MarginalPrecisionError as failure:
            shifted = _center_prior(rows, self)
            if shifted is None:
                raise
            centered, centered_prior, edge_offset, final_offset = shifted
            if (np.array_equal(centered, rows) and edge_offset == 0.0 and final_offset == 0.0):
                raise
            try:
                return _restore_centered_decoded(rows, centered_prior._decode_rows(centered),
                                                  prior=self, edge_offset=edge_offset,
                                                  final_offset=final_offset)
            except ValueError:
                raise failure from None

    def _decode_rows(self, rows: np.ndarray) -> Decoded | None:
        """``decode`` in Python, without its retry."""
        found, best = passes.shares(self, rows), passes.best(self, rows)
        if found is None or best is None:
            failure = passes.lost(self, rows, "prior decoding")
            if failure is not None:
                raise failure
            return None
        log_z, marginals = found
        if not math.isfinite(log_z):
            raise ValueError("prior normalizer arithmetic is not finite")
        return Decoded(best, log_z, marginals, self)


def tilt_prior(prior: ArityPrior, log_factors: Sequence[float]) -> ArityPrior:
    """Multiply each symbol's edge weights by a positive factor (§27.13)."""
    factors = np.asarray(log_factors, dtype=np.float64)
    if factors.shape != (len(prior.alphabet),) or not np.all(np.isfinite(factors)):
        raise ValueError("requires one finite log factor per prior symbol")
    with np.errstate(over="ignore"):
        weights = np.asarray(prior.log_weights) + factors
    finite = np.isfinite(prior.log_weights)
    if np.any(finite & ~np.isfinite(weights)):
        raise ValueError("tilted edge weights overflow")
    for state, symbol in np.argwhere(finite & (np.abs(weights) >= 67108864.0)):
        try:
            _partition_log_product(float(prior.log_weights[state, symbol]),
                                   float(factors[symbol]), "tilt")
        except _PartitionArithmeticError as exc:
            raise ValueError("tilted edge weights lose precision") from exc
    return ArityPrior(prior.alphabet, prior.transitions, weights, prior.log_final, prior.start)


from reference.priors.factories import (
    format_prior as format_prior,
    complete_prior as complete_prior,
    height_prior as height_prior,
)
from reference.priors.decoding import (
    Decoded as Decoded,
    format_sequence_risk as format_sequence_risk,
    sequence_log_weight as sequence_log_weight,
    _generic_format_sequence_risk as _generic_format_sequence_risk,
)
from reference.priors.selection import select_prior as select_prior
