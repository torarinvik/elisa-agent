"""The passes over a weighted automaton in Python: what the kernels compute (§27.2)."""

from __future__ import annotations

import math
from collections.abc import Iterator
from typing import TYPE_CHECKING

import numpy as np

from nca.priors import _MarginalPrecisionError, _PartitionArithmeticError
from reference.priors.arithmetic import _partition_log_add, _partition_log_product

if TYPE_CHECKING:
    from reference.priors import ArityPrior


def _moves(prior: ArityPrior, row: np.ndarray, state: int) -> Iterator[tuple[int, int, float, float]]:
    """Each class a state can read with some weight, where it leads, its reading and its edge's weight."""
    for column, target in enumerate(prior.transitions[state].tolist()):
        reading, edge = float(row[column]), float(prior.log_weights[state, column])
        if target >= 0 and reading != -math.inf and edge != -math.inf:
            yield column, target, reading, edge


def _endings(prior: ArityPrior, masses: dict[int, float]) -> Iterator[tuple[int, float, float]]:
    """The states, in order, where a sequence may end, with their masses and last weights."""
    for state in sorted(masses):
        if prior.log_final[state] != -math.inf:
            yield state, masses[state], float(prior.log_final[state])


def log_normalizer(prior: ArityPrior, rows: np.ndarray) -> float:
    """The log of all accepted weight, or NaN where finite weights have no finite sum."""
    masses = {int(prior.start): 0.0}
    for row in rows:
        following: dict[int, float] = {}
        for state in sorted(masses):
            for _, target, reading, edge in _moves(prior, row, state):
                through = masses[state] + (reading + edge)
                if not math.isfinite(through):
                    return math.nan
                following[target] = _added(following.get(target, -math.inf), through)
        masses = following
    total = -math.inf
    for _, mass, final in _endings(prior, masses):
        if not math.isfinite(mass + final):
            return math.nan
        total = _added(total, mass + final)
    return total


def _added(left: float, right: float) -> float:
    with np.errstate(over="ignore"):
        return float(np.logaddexp(left, right))


def best(prior: ArityPrior, rows: np.ndarray) -> tuple[int, ...] | None:
    """The likeliest accepted sequence, the first found among equals. None if there is none or a sum lost precision."""
    masses = {int(prior.start): 0.0}
    choices: list[dict[int, tuple[int, int]]] = []
    try:
        for row in rows:
            following: dict[int, float] = {}
            chosen: dict[int, tuple[int, int]] = {}
            for state in sorted(masses):
                for column, target, reading, edge in _moves(prior, row, state):
                    candidate = _product(masses[state], _product(reading, edge))
                    if candidate > following.get(target, -math.inf):
                        following[target], chosen[target] = candidate, (state, column)
            masses = following
            choices.append(chosen)
        weights = {state: _product(mass, final) for state, mass, final in _endings(prior, masses)}
    except _PartitionArithmeticError:
        return None
    if not weights:
        return None
    state = max(weights, key=weights.__getitem__)
    symbols = []
    for chosen in reversed(choices):
        state, column = chosen[state]
        symbols.append(int(prior.alphabet[column]))
    return tuple(reversed(symbols))


def shares(prior: ArityPrior, rows: np.ndarray) -> tuple[float, np.ndarray] | None:
    """The log of all accepted weight and each class's share of it, or None if a sum lost precision."""
    try:
        return _shares(prior, rows)
    except (_PartitionArithmeticError, OverflowError):
        return None


def _shares(prior: ArityPrior, rows: np.ndarray) -> tuple[float, np.ndarray] | None:
    forward = [{int(prior.start): 0.0}]
    for row in rows:
        following: dict[int, float] = {}
        for state in sorted(forward[-1]):
            for _, target, reading, edge in _moves(prior, row, state):
                through = _product(forward[-1][state], _product(reading, edge))
                following[target] = _partition_log_add(following.get(target, -math.inf), through, "prior decoder")
        forward.append(following)
    log_z = -math.inf
    for _, mass, final in _endings(prior, forward[-1]):
        log_z = _partition_log_add(log_z, _product(mass, final), "prior decoder")
    if log_z == -math.inf:
        return None
    marginals = np.zeros_like(rows)
    backward = {state: final for state, _, final in _endings(prior, forward[-1])}
    for k in reversed(range(len(rows))):
        preceding: dict[int, float] = {}
        for state in sorted(forward[k]):
            for column, target, reading, edge in _moves(prior, rows[k], state):
                if target in backward:
                    exponent = forward[k][state]
                    for factor in (reading, edge, backward[target], -log_z):
                        exponent = _product(exponent, factor)
                    marginals[k, column] += math.exp(exponent)
                    onward = _product(_product(reading, edge), backward[target])
                    preceding[state] = _partition_log_add(preceding.get(state, -math.inf), onward, "prior decoder")
        backward = preceding
    return log_z, marginals


def _product(left: float, right: float) -> float:
    return _partition_log_product(left, right, "prior decoder")


def lost(prior: ArityPrior, rows: np.ndarray, what: str) -> ValueError | None:
    """The refusal of WHAT if some sequence has weight after all, which a lost sum hid."""
    log_z = log_normalizer(prior, rows)
    if math.isnan(log_z) or log_z == math.inf:
        raise ValueError("prior normalizer arithmetic is not finite")
    return None if log_z == -math.inf else _MarginalPrecisionError(f"{what} unavailable despite nonzero mass")
