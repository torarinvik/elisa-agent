"""Readings decoded and accounted for whole, in one native call each."""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

import numpy as np

from nca import decoding, priors
from nca.prefix.vocabulary import RankedVocabulary, _ranks
from nca.priors import ArityPrior


def _kernel(prior: ArityPrior | None) -> Any:
    """The native module that decodes under ``prior``, or under the format alone."""
    return decoding._NATIVE if prior is None else priors._NATIVE


def _read_at_once(readings: Sequence[Sequence[float]], vocabulary: RankedVocabulary,
                  prior: ArityPrior | None) -> list[int] | None:
    """Each position's class as one native call decodes it, or none where no sequence has any weight.
    ``None`` without the kernel, and where it cannot take the readings or refuses them."""
    kernel = _kernel(prior)
    native = getattr(kernel, "read_terms" if prior is None else "read_weighed", None)
    if native is None or not len(readings):
        return None
    scores = np.asarray(readings, dtype=np.float64)
    ranks = _ranks(readings)
    if scores.shape != (len(readings), len(vocabulary.symbols)) or (ranks is not None and ranks.shape != scores.shape):
        return None
    classes = np.empty(len(scores), dtype=np.int64)
    try:
        found = native(scores.reshape(-1), np.empty(0) if ranks is None else ranks.reshape(-1), vocabulary.class_arities,
                       *(() if prior is None else prior._tables()), classes)
    except kernel.DecodingError:
        return None
    return classes.tolist() if found else []


def _account_at_once(log_probs: np.ndarray, order: tuple[int, ...], prior: ArityPrior | None,
                     arities: Sequence[int]) -> list[float] | None:
    """Each position's share of the chance that ``arities`` are wrong, from one native call, or none where
    no sequence has any weight. ``None`` without the kernel, and where it refuses the rows."""
    kernel = _kernel(prior)
    native = getattr(kernel, "account_terms" if prior is None else "account_weighed", None)
    if native is None:
        return None
    shares = np.empty(len(arities))
    automaton = (np.asarray(order, dtype=np.int64),) if prior is None else prior._tables()
    try:
        risk = native(np.ascontiguousarray(log_probs, dtype=np.float64).reshape(-1), *automaton,
                      np.asarray(arities, dtype=np.int64), shares)
    except kernel.DecodingError:
        return None
    return [] if risk is None else shares.tolist()
