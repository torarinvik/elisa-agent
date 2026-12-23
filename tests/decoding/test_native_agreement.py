"""The whole native decodes answer as Python's reference does: the same sequences, scores, refusals and ties."""

from __future__ import annotations

import math
from collections.abc import Callable
from typing import Any

from cursor_reference import CertifiedSplitReference, SplitReference
import numpy as np
import pytest
from reference import formats
from reference import priors as weighted

from nca import decoding, native, priors

KERNEL: Any = native.load("decoding")

pytestmark = pytest.mark.skipif(getattr(KERNEL, "decode_terms", None) is None,
                                reason="native decoding not built")
ALPHABETS = ((0, 1, 2), (2, 0, 1), (0, 1, 3), (0, 2), (5, 0, 2, 1), (0, 10 ** 30, 1), (0, 2 ** 31, 2))


def drawn_rows(rng: np.random.Generator, length: int, width: int) -> np.ndarray:
    """Weights of many kinds: probabilities, ties, holes, and magnitudes at which sums lose precision or overflow."""
    kinds: tuple[Callable[[], np.ndarray], ...] = (
        lambda: drawn_probabilities(rng, length, width),
        lambda: rng.choice([-np.inf, -1000.0, -2.0, 0.0, 0.0], size=(length, width)),
        lambda: rng.choice([-1e15, 1e15, 1e15 + 1, -np.inf, 0.0], size=(length, width)),
        lambda: rng.choice([-1e308, 1e308, -np.inf, 0.0], size=(length, width)),
        lambda: rng.normal(size=(length, width)) * 10.0 ** rng.integers(0, 9) + 10.0 ** rng.integers(0, 12))
    return kinds[rng.integers(len(kinds))]()


def drawn_probabilities(rng: np.random.Generator, length: int, width: int) -> np.ndarray:
    with np.errstate(divide="ignore"):
        rows = np.log(rng.dirichlet(np.full(width, rng.choice([0.05, 0.5, 2.0])), size=length))
    return np.minimum(np.round(rows), -1.5) if rng.random() < 0.3 else rows


def drawn_prior(rng: np.random.Generator, width: int) -> priors.ArityPrior:
    states, scale = int(rng.integers(1, 6)), 10.0 ** rng.integers(0, 9)
    edges, final = rng.normal(size=(states, width)) * scale, rng.normal(size=states) * scale
    edges[rng.random((states, width)) < 0.2] = -np.inf
    final[rng.random(states) < 0.4] = -np.inf
    if rng.random() < 0.3:
        edges, final = np.round(edges), np.round(final)
    return priors.ArityPrior(tuple(range(width)), rng.integers(-1, states, size=(states, width)), edges, final,
                             int(rng.integers(states)))


def outcome(call: Callable[..., Any], *arguments: Any) -> Any:
    try:
        return call(*arguments)
    except ValueError as error:
        return "refused", isinstance(error, priors._PartitionArithmeticError)


def agree(actual: Any, expected: Any) -> bool:
    if isinstance(actual, (priors.Decoded, decoding.Banded)):
        return isinstance(expected, type(actual)) and agree(tuple(vars(actual).values())[:4], tuple(vars(expected).values())[:4])
    if isinstance(actual, tuple):
        return isinstance(expected, tuple) and len(actual) == len(expected) and all(map(agree, actual, expected))
    if isinstance(actual, (float, np.ndarray)):
        return np.shape(actual) == np.shape(expected) and bool(np.allclose(actual, expected, rtol=1e-11, atol=1e-11))
    if isinstance(actual, priors.ArityPrior):
        return isinstance(expected, priors.ArityPrior) and all(
            np.array_equal(getattr(actual, name), getattr(expected, name)) for name in vars(actual))
    return actual == expected


def in_reference(prior: priors.ArityPrior) -> weighted.ArityPrior:
    return weighted.ArityPrior(prior.alphabet, prior.transitions, prior.log_weights, prior.log_final, prior.start)


def reference_of(call: Callable[..., Any]) -> Callable[..., Any]:
    """The function of the reference with this one's name, or the method of the same prior there."""
    owner = getattr(call, "__self__", None)
    if isinstance(owner, priors.ArityPrior):
        return getattr(in_reference(owner), call.__name__)
    return getattr(formats, call.__name__, None) or getattr(weighted, call.__name__)


def both(call: Callable[..., Any], *arguments: Any, against: Callable[..., Any] | None = None) -> Any:
    """Call the package and the reference, and hand back what both answered."""
    actual, expected = outcome(call, *arguments), outcome(against or reference_of(call), *arguments)
    assert agree(actual, expected), (actual, expected)
    return actual


@pytest.mark.parametrize("seed", range(40))
def test_format_decodes_agree(seed: int) -> None:
    rng = np.random.default_rng([3101, seed])
    for alphabet in ALPHABETS:
        length = int(rng.integers(1, 12))
        rows = drawn_rows(rng, length, len(alphabet))
        both(decoding.decode, rows, alphabet)
        both(decoding.decode_banded, drawn_probabilities(rng, length, len(alphabet)), alphabet, 10.0 ** -rng.integers(1, 9))
        both(priors.format_sequence_risk, rows, alphabet, tuple(alphabet[j] for j in rng.integers(len(alphabet), size=length)))


@pytest.mark.parametrize("seed", range(40))
def test_prior_decodes_agree(seed: int) -> None:
    rng = np.random.default_rng([3102, seed])
    for _ in range(6):
        width, length = int(rng.integers(1, 5)), int(rng.integers(0, 9))
        prior, rows = drawn_prior(rng, width), drawn_rows(rng, length, width)
        both(prior.decode, rows)
        best = both(prior.best, rows)
        both(prior.log_normalizer, rows)
        both(prior.supports, rows)
        both(prior.sequence_risk, rows, tuple(int(j) for j in rng.integers(-1, width + 1, size=length)))
        if best is not None and best[:1] != ("refused",):
            both(prior.sequence_risk, rows, best)
        base = np.broadcast_to(np.log(rng.dirichlet(np.ones(width))), (length, width))
        both(prior.log_evidence, np.log(rng.dirichlet(np.ones(width), size=length)), base)


@pytest.mark.parametrize("seed", range(20))
def test_structural_priors_and_selection_agree(seed: int) -> None:
    rng = np.random.default_rng([3103, seed])
    base = np.log(rng.dirichlet(np.ones(3)))
    readings = [np.log(rng.dirichlet(np.ones(3), size=int(rng.integers(1, 7)))) for _ in range(6)]
    drawn = [drawn_prior(rng, 3) for _ in range(3)]

    def selected(module: Any, made: Callable[[priors.ArityPrior], priors.ArityPrior], options: dict[str, float]) -> tuple[Any, ...]:
        candidates = [module.complete_prior, lambda _: made(drawn[0]), lambda size: made(drawn[1 + size % 2]), module.format_prior]
        return tuple(vars(module.select_prior(candidates, readings, base, **options)).values())

    for options in ({}, {"score_error": 0.5}, {"score_clip": 1.0, "alpha": 0.1}):
        both(lambda: selected(priors, lambda prior: prior, options), against=lambda: selected(weighted, in_reference, options))

    def shape(factory: Callable[[int], priors.ArityPrior | None], size: int) -> tuple[Any, ...] | None:
        prior = factory.__wrapped__(size)
        return None if prior is None else (prior.alphabet, prior.transitions, prior.log_final, prior.start)

    for name, size in (("format_prior", seed + 1), ("complete_prior", seed + 1), ("height_prior", seed % 7)):
        both(lambda: shape(getattr(priors, name), size), against=lambda: shape(getattr(weighted, name), size))


@pytest.mark.parametrize("seed", range(20))
def test_cursors_agree_at_every_step(seed: int) -> None:
    rng = np.random.default_rng([3104, seed])
    for alphabet in ALPHABETS[:5]:
        length, width = int(rng.integers(1, 12)), len(alphabet)
        rows = drawn_probabilities(rng, length, width)
        cursors = decoding.Split(rows, alphabet), SplitReference(rows, alphabet)
        bands = decoding.CertifiedSplit(rows, alphabet, 1e-3), CertifiedSplitReference(rows, alphabet, 1e-3)
        assert type(cursors[0]) is decoding.Split and type(bands[0]) is decoding.CertifiedSplit
        for _ in range(8):
            k, row = int(rng.integers(length)), drawn_probabilities(rng, 1, width)[0]
            assert agree(*(cursor.scores(k, row) for cursor in cursors))
            assert agree(*(cursor.climb(k, row) for cursor in cursors))
            assert agree(*(cursor.best(k) for cursor in cursors))
            answer, expected = (band.climb(k, row) for band in bands)
            assert agree(answer, expected)
            assert agree(*((band.changes, band.rebuilds, band.log_upper) for band in bands))
            if answer is not None:
                assert agree(*(band.sequence_risk(answer.arities) for band in bands))
                assert not math.isnan(answer.risk)
            assert agree(*(band.climb_normalizer(k, rows[k]) for band in bands))
            for cursor in cursors:
                cursor.climb(k, rows[k])
