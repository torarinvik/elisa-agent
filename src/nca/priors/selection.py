"""Held-out evidence selection among supplied structural priors."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
import math
import numpy as np
from nca.priors import ArityPrior, _native_alphabet
from nca.priors.arithmetic import _kernel, _native_refusal


@dataclass(frozen=True)
class PriorSelection:
    index: int
    scores: tuple[float, ...]
    samples: int
    score_error: float = 0.0
    score_clip: float | None = None
    alpha: float | None = None


def select_prior(candidates: Sequence[Callable[[int], ArityPrior | None]],
                 readings: Iterable[np.ndarray], log_base: np.ndarray,
                 alphabet: Sequence[int] = (0, 1, 2), *,
                 score_error: float = 0.0, score_clip: float | None = None,
                 alpha: float | None = None) -> PriorSelection:
    """Empirical summed-evidence selection on unlabeled held-out readings.

    With a supplied uniform error bound on summed scores, choose the first
    candidate within twice that bound of the empirical best (§27.9). Order
    must be declared in advance, broadest support first if that is the policy.
    The default is empirical maximization with exact ties. This API does not
    estimate or certify score_error; it also performs no risk certification
    or automatic installation. Without clipping, None providers are excluded;
    with clipping, unavailability receives -B. Zero base mass in a provided
    model remains invalid rather than zero evidence.
    Supplying score_clip B and alpha clips each log evidence to [-B,B] and
    derives B*sqrt(2*n*log(2*K/alpha)) as the simultaneous total-score error.
    Its outward rounding assumes the platform logarithm is within one ulp.
    This requires IID observations, fixed models/base/B/K, and valid base
    normalizers wherever a provider supplies a model. It bounds clipped-score means, not raw evidence
    or answer errors. Each reading is copied before provider callbacks so all
    candidates score the same snapshot. The concentration step is not formalized in Lean.
    """
    if not math.isfinite(score_error) or score_error < 0:
        raise ValueError("score_error must be finite and nonnegative")
    if (score_clip is None) != (alpha is None):
        raise ValueError("score_clip and alpha must be supplied together")
    if score_clip is not None:
        if (not math.isfinite(score_clip) or score_clip <= 0 or alpha is None
                or not math.isfinite(alpha) or not 0 < alpha < 1 or score_error != 0):
            raise ValueError("bounded scoring requires positive finite clipping, 0 < alpha < 1, and no manual error")
    candidates = tuple(candidates)
    alphabet = tuple(alphabet)
    base = np.array(log_base, dtype=np.float64, copy=True)
    base.setflags(write=False)
    if (not candidates or base.shape != (len(alphabet),)
            or np.any(np.isnan(base)) or np.any(base > 0)
            or not np.isclose(np.exp(base).sum(), 1.0, rtol=0, atol=1e-12)):
        raise ValueError("requires candidates and a normalized shared base vector")
    native, count = _kernel(), len(candidates)
    symbols = _native_alphabet(alphabet)
    try:
        selection = native.open_selection(base, symbols, count, score_error, score_clip or 0.0, alpha or 0.0)
    except native.DecodingError as error:
        raise _native_refusal(error, "selection") from None
    for observation in readings:
        # The kernel keeps its own copy of each reading, which providers cannot change.
        rows = np.ascontiguousarray(observation, dtype=np.float64)
        if rows.ndim != 2 or rows.shape[1] != len(alphabet):
            raise ValueError("readings must be matrices over the shared alphabet")
        length = len(rows)
        try:
            native.selection_observe(selection, rows.reshape(-1))
        except native.DecodingError:
            raise ValueError("readings must be normalized and supported by the shared base") from None
        place = _advanced(selection, 0)
        while place < count:
            prior = candidates[place](length)
            if prior is not None and prior.alphabet != alphabet:
                raise ValueError("candidate alphabet must match the shared base")
            _scored(selection, place, prior)
            place = _advanced(selection, place + 1)
    try:
        found = native.selection_finish(selection)
    except native.DecodingError as error:
        raise _native_refusal(error, "selection", Overflow="derived score error overflow",
                              Partition="summed evidence overflow or loses precision",
                              NoMass="requires observations and at least one finite-evidence candidate") from None
    return PriorSelection(found["index"], tuple(found["scores"]), found["count"], found["tolerance"], score_clip, alpha)


def _advanced(selection: object, place: int) -> int:
    """Score from candidate PLACE on, up to the first whose prior the kernel lacks."""
    native = _kernel()
    try:
        return native.selection_advance(selection, place)
    except native.DecodingError as error:
        raise _score_refusal(error) from None


def _scored(selection: object, place: int, prior: ArityPrior | None) -> None:
    native = _kernel()
    try:
        if prior is None:
            native.selection_without(selection, place)
        else:
            native.selection_score(selection, place, *prior._tables())
    except native.DecodingError as error:
        raise _score_refusal(error) from None


def _score_refusal(error: RuntimeError) -> ValueError:
    return _native_refusal(error, "summed evidence", Overflow="candidate evidence must be finite or negative infinity",
                           Partition="summed evidence overflow or loses precision",
                           NoMass="candidate prior has zero mass under the base")
