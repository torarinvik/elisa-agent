"""Prefix parsing, counter decoding and banded decoding in Python and NumPy, for arities of any size (§21–23)."""

from __future__ import annotations

import math
from collections.abc import Sequence
from itertools import accumulate

import numpy as np

import nca.decoding
# The cursors have a reference of their own, in cursor_reference.
from nca.decoding import (Banded as Banded, CertifiedSplit as CertifiedSplit, Split as Split, _format_rows,
                          _valid_arities as _valid_arities)
from nca.priors import _MarginalPrecisionError
from reference.priors import (Decoded as Decoded, _center_log_rows, _generic_format_sequence_risk as _format_sequence_risk,
                              _restore_centered_decoded, risk_from_log_weight as risk_from_log_weight, sequence_log_weight as sequence_log_weight)

_NOT_LOG_WEIGHTS = nca.decoding._NOT_LOG_WEIGHTS


def _format_inputs(log_probs: np.ndarray, alphabet: Sequence[int]) -> np.ndarray:
    rows = np.asarray(_format_rows(log_probs, alphabet))
    if np.any(np.isnan(rows)) or np.any(np.isposinf(rows)):
        raise ValueError(_NOT_LOG_WEIGHTS)
    return rows


def parse(arities: Sequence[int]) -> list[list[int]] | None:
    """Children of each symbol of a prefix term, by position; ``None`` if the
    arities do not form exactly one term."""
    if not len(arities) or not _valid_arities(arities):
        return None
    children: list[list[int]] = [[] for _ in arities]
    pending: list[tuple[int, int]] = []
    for k, value in enumerate(arities):
        if k:
            if not pending:
                return None
            parent, remaining = pending[-1]
            children[parent].append(k)
            if remaining == 1:
                pending.pop()
            else:
                pending[-1] = (parent, remaining - 1)
        count = int(value)
        if count > len(arities) - k - 1:
            return None
        if count:
            pending.append((k, count))
    return children if not pending else None


def _format_decode_with_retry(log_probs: np.ndarray, alphabet: Sequence[int]) -> Decoded | None:
    try:
        with np.errstate(over="ignore"):
            return _decode_reference_once(log_probs, alphabet)
    except _MarginalPrecisionError as failure:
        centered = _center_log_rows(log_probs)
        if centered is None or np.array_equal(centered, log_probs):
            raise
        try:
            return _restore_centered_decoded(log_probs, _decode_reference_once(centered, alphabet))
        except ValueError:
            raise failure from None


def _checked_log_sum(left: np.ndarray | float, right: np.ndarray | float) -> np.ndarray:
    with np.errstate(over="ignore", invalid="ignore"):
        result = np.add(left, right)
    if np.any(np.isfinite(left) & np.isfinite(right) & ~np.isfinite(result)):
        raise ValueError("format decoding arithmetic is not finite")
    return result


def decode(log_probs: np.ndarray, alphabet: Sequence[int] = (0, 1, 2)) -> Decoded | None:
    """The dynamic programs in log space, with all states
    ``n ≤ m − k`` that can still be completed at position ``k``."""
    log_probs = _format_inputs(log_probs, alphabet)
    return _format_decode_with_retry(log_probs, alphabet)


def _decode_reference_once(log_probs: np.ndarray, alphabet: Sequence[int]) -> Decoded | None:
    m = len(log_probs)
    if m == 0:
        return None
    width = m + 2
    # Determine which states have a supported completion without adding weights.
    completable = np.zeros((m + 1, width), dtype=bool)
    completable[m, 0] = True
    for k in range(m - 1, -1, -1):
        for j, a in enumerate(alphabet):
            a = int(a)
            span = min(a + width - 1, width) - a
            if span > 0 and log_probs[k, j] != -np.inf:
                completable[k, 1:1 + span] |= completable[k + 1, a:a + span]
    if not completable[0, 1]:
        return None
    forward = np.full((m + 1, width), -np.inf)
    best = np.full((m + 1, width), -np.inf)
    choice = np.zeros((m + 1, width), dtype=np.int64)
    forward[0, 1] = best[0, 1] = 0.0
    for k in range(m):
        live = m - k - 1
        for j, a in enumerate(alphabet):
            a = int(a)
            low, high = a, a + width - 1  # state n ≥ 1 moves to n − 1 + a
            span = min(high, width, live + 1) - low
            if span <= 0:
                continue
            step = log_probs[k, j]
            supported = completable[k + 1, low:low + span]
            source = np.where(supported, forward[k, 1:1 + span], -np.inf)
            forward[k + 1, low:low + span] = np.logaddexp(
                forward[k + 1, low:low + span], _checked_log_sum(source, step))
            candidate = _checked_log_sum(np.where(supported, best[k, 1:1 + span], -np.inf), step)
            better = candidate > best[k + 1, low:low + span]
            best[k + 1, low:low + span][better] = candidate[better]
            choice[k + 1, low:low + span][better] = j
        forward[k + 1, live + 1:] = best[k + 1, live + 1:] = -np.inf
    log_z = float(forward[m, 0])
    if log_z == -np.inf:
        return None
    arities = []
    state = 0
    for k in range(m, 0, -1):
        a = alphabet[int(choice[k, state])]
        arities.append(a)
        state = state + 1 - a
    backward = np.full((m + 1, width), -np.inf)
    backward[m, 0] = 0.0
    marginals = np.zeros((m, len(alphabet)))
    for k in range(m - 1, -1, -1):
        for j, a in enumerate(alphabet):
            a = int(a)
            span = min(a + width - 1, width) - a
            if span <= 0:
                continue
            # Unreachable prefix states cannot contribute to any complete path.
            suffix = np.where(forward[k, 1:1 + span] != -np.inf,
                              backward[k + 1, a:a + span], -np.inf)
            through = _checked_log_sum(log_probs[k, j], suffix)
            backward[k, 1:1 + span] = np.logaddexp(backward[k, 1:1 + span], through)
            marginals[k, j] = np.exp(np.logaddexp.reduce(_checked_log_sum(forward[k, 1:1 + span], through))
                                     - log_z)
    return Decoded(tuple(reversed(arities)), log_z, marginals)


def _tail_mass_summary(log_probs: np.ndarray, reference: Sequence[int]) -> tuple[float, float]:
    row_totals = np.logaddexp.reduce(log_probs, axis=1, initial=-np.inf)
    factor = math.fsum(max(0.0, float(value)) for value in row_totals)
    off = np.array(log_probs, dtype=np.float64, copy=True)
    off[np.arange(len(reference)), np.asarray(reference, dtype=np.int64)] = -np.inf
    return float(np.logaddexp.reduce(off.reshape(-1), initial=-np.inf)), factor


def _band_log_tail(log_off: float, changes: int, log_factor: float = 0.0) -> float:
    if log_off == -math.inf:
        return -math.inf
    tail = changes * log_off - math.lgamma(changes + 1) + log_factor
    if not math.isfinite(tail):
        raise ValueError("band tail arithmetic is not finite")
    return tail


def _initial_band_changes(log_off: float, slack: float, length: int, log_factor: float = 0.0) -> int:
    log_slack = math.log(slack)
    j = 1
    while j <= length and _band_log_tail(log_off, j, log_factor) > log_slack:
        j += 1
    return j


def _valid_reference(reference: Sequence[int], width: int) -> bool:
    values = np.asarray(reference)
    if values.ndim != 1:
        return False
    if not values.size:
        return True
    if values.dtype.kind == "i":
        return not (np.any(values < 0) or np.any(values >= width))
    if values.dtype.kind == "u":
        return not np.any(values >= width)
    return _valid_arities(reference) and all(j < width for j in reference)


def band_changes(log_probs: np.ndarray, reference: Sequence[int], slack: float) -> tuple[int, float]:
    if not 0 < slack < 1:
        raise ValueError("slack must be strictly between zero and one")
    if (log_probs.ndim != 2 or log_probs.shape[0] != len(reference)
            or log_probs.shape[1] == 0 or np.any(np.isnan(log_probs))
            or np.any(log_probs > 0)
            or np.any(np.exp(log_probs).sum(axis=1) > 1 + 1e-12)
            or not _valid_reference(reference, log_probs.shape[1])):
        raise ValueError("reference must index each valid log-probability row")
    log_off, log_factor = _tail_mass_summary(log_probs, reference)
    j = _initial_band_changes(log_off, slack, len(reference), log_factor)
    log_tail = -math.inf if j > len(reference) else _band_log_tail(log_off, j, log_factor)
    tail = math.exp(log_tail)
    return j, math.nextafter(0.0, 1.0) if tail == 0.0 and math.isfinite(log_tail) else tail


def _banded_inputs(log_probs: np.ndarray, alphabet: Sequence[int], slack: float) -> np.ndarray:
    rows = _format_inputs(log_probs, alphabet)
    if not 0 < slack < 1:
        raise ValueError("slack must be strictly between zero and one")
    if np.any(rows > 0) or np.any(np.exp(rows).sum(axis=1) > 1 + 1e-12):
        raise ValueError("rows must contain log probabilities with mass at most one")
    return rows


def decode_banded(log_probs: np.ndarray, alphabet: Sequence[int] = (0, 1, 2),
                  slack: float = 1e-4) -> Banded | None:
    """``decode_banded`` in NumPy, for arities of any size."""
    log_probs = _banded_inputs(log_probs, alphabet, slack)
    m = len(log_probs)
    if m == 0:
        return None
    reference = np.argmax(log_probs, axis=1)
    log_off, log_factor = _tail_mass_summary(log_probs, reference)
    changes = _initial_band_changes(log_off, slack, m, log_factor)
    centre = list(accumulate((int(alphabet[j]) - 1 for j in reference), initial=1))
    arity_bound = int(max(alphabet))
    while True:
        half = arity_bound * (changes - 1)
        full = all(c - half <= 0 and c + half >= m - k for k, c in enumerate(centre))
        passes = _banded_passes(log_probs, alphabet, centre, half)
        log_tail = -math.inf if full or changes > m else _band_log_tail(log_off, changes, log_factor)
        if passes is not None and log_tail <= math.log(slack) + passes[0]:
            break
        if log_tail == -math.inf:
            return None
        changes += 1
    log_z, log_x, arities = passes
    risk = risk_from_log_weight(log_x, float(np.logaddexp(log_z, log_tail)))
    if risk == 0.0:
        risk = _format_sequence_risk(log_probs, alphabet, arities)
    return Banded(arities, risk, log_x >= log_tail, changes, 2 * half + 1)


def _banded_passes(log_probs: np.ndarray, alphabet: Sequence[int], centre: Sequence[int],
                   half: int) -> tuple[float, float, tuple[int, ...]] | None:
    """Sum and max passes over states within ``half`` of ``centre``: the log
    weight of the band, the log weight of its best sequence, and that sequence."""
    m = len(log_probs)
    if m == 0:
        return None
    first, last = int(centre[0]), int(centre[m])
    if (not max(0, first - half) <= 1 <= min(m, first + half)
            or not last - half <= 0 <= last + half):
        return None
    width = m + 2
    # Bound every m-step path well inside the finite range, leaving room for
    # the logarithm of the finite number of paths accumulated by logaddexp.
    finite = np.abs(log_probs[np.isfinite(log_probs)])
    safe = not len(finite) or float(finite.max()) <= np.finfo(np.float64).max / (4 * (m + 1))
    forward = np.full((m + 1, width), -np.inf)
    best = np.full((m + 1, width), -np.inf)
    choice = np.zeros((m + 1, width), dtype=np.int64)
    forward[0, 1] = best[0, 1] = 0.0
    for k in range(m):
        centre_k = int(centre[k + 1])
        for j, a in enumerate(alphabet):
            a = int(a)
            low = max(a, 0, centre_k - half)
            high = min(a + width - 1, width, m - k, centre_k + half + 1)
            span = high - low
            if span <= 0:
                continue
            step = log_probs[k, j]
            source = 1 + low - a
            incoming = forward[k, source:source + span]
            incoming = incoming + step if safe else _checked_log_sum(incoming, step)
            forward[k + 1, low:high] = np.logaddexp(
                forward[k + 1, low:high], incoming)
            previous_best = best[k, source:source + span]
            candidate = previous_best + step if safe else _checked_log_sum(previous_best, step)
            better = candidate > best[k + 1, low:high]
            best[k + 1, low:high][better] = candidate[better]
            choice[k + 1, low:high][better] = j
    if forward[m, 0] == -np.inf:
        return None
    arities = []
    state = 0
    for k in range(m, 0, -1):
        a = alphabet[int(choice[k, state])]
        arities.append(a)
        state = state + 1 - a
    return float(forward[m, 0]), float(best[m, 0]), tuple(reversed(arities))
