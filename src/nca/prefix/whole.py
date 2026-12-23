"""Readings decoded and accounted for whole, in one native call each."""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np

from nca.prefix.vocabulary import RankedVocabulary, _ranks
from nca.priors import ArityPrior, _kernel


def _read_at_once(readings: Sequence[Sequence[float]], vocabulary: RankedVocabulary,
                  prior: ArityPrior | None) -> list[int] | None:
    """Each position's class as one native call decodes it, or none where no sequence has any weight.
    ``None`` where the kernel cannot take the readings or refuses them."""
    if not len(readings):
        return None
    kernel = _kernel()
    native = kernel.read_terms if prior is None else kernel.read_weighed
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
    no sequence has any weight. ``None`` where the kernel refuses the rows."""
    kernel = _kernel()
    native = kernel.account_terms if prior is None else kernel.account_weighed
    shares = np.empty(len(arities))
    automaton = (np.asarray(order, dtype=np.int64),) if prior is None else prior._tables()
    try:
        risk = native(np.ascontiguousarray(log_probs, dtype=np.float64).reshape(-1), *automaton,
                      np.asarray(arities, dtype=np.int64), shares)
    except kernel.DecodingError:
        return None
    return [] if risk is None else shares.tolist()
