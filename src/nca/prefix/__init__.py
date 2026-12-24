"""Reading and evaluating prefix terms over any ranked vocabulary (§18–22, §27).

A domain supplies a ``RankedVocabulary`` (its symbols and their arities), the
meaning of each symbol (``semantics``: a node's value from its children's
values), and optionally which symbols a least-weight valid certificate must
evaluate (``evaluates``; by default every symbol). ``PrefixEvaluator`` turns
per-position distributions over the vocabulary into the value of the term they
spell in prefix order, and declares the risk accounts of §18.5 (certificate),
§19 (detection by the format), §21 (correction by decoding) and §27 (priors),
together with their floors (§22). Nothing here depends on what the symbols
mean.
"""

from __future__ import annotations

import copy
from collections.abc import Callable, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from functools import lru_cache
from typing import Any

import numpy as np
import torch

from nca.abi import Manifest
from nca.decoding import parse
from nca.held import Held
from nca.ladder import Decision, _lower_values
from nca.ladder.engine import _above
from nca.priors import ArityPrior, _kernel, _native_refusal

Semantics = Callable[[str, Sequence[Any]], Any]
"""The value of a node labeled with a symbol, given its children's values."""

Evaluates = Callable[[Sequence[str], Sequence[Sequence[int]], Sequence[float], Sequence[float]],
                     set[int]]
"""The symbols a least-weight valid certificate evaluates, given the parsed
children, the weight ``full[k]`` of evaluating symbol ``k`` and the weight
``shape[k]`` of skipping it (``NCA.bestCert``)."""


DETECTION = ("none", "markov", "pairs")


@dataclass
class CorrectionState:
    """What the kernel keeps for one solve; never shared between terms."""

    kept: Any = None
    opened_for: tuple[Any, ...] = ()
    chances: object = None
    risks: object = None

    def evaluation(self, evaluator: PrefixEvaluator, prior: ArityPrior | None) -> Any:
        """The kernel's evaluation, a new one for another evaluator, setting or prior."""
        wanted = evaluator, prior, evaluator.settings
        if self.kept is None or any(old is not new for old, new in zip(self.opened_for[:2], wanted)) or self.opened_for[2] != wanted[2]:
            self.kept, self.opened_for, self.chances, self.risks = evaluator.opened(prior), wanted, None, None
        return self.kept

    def heed(self, chances: object, risks: object) -> None:
        """Have the kernel ask again for what comes from elsewhere now."""
        if self.chances is not chances or self.risks is not risks:
            _kernel().evaluation_forget(self.kept, self.chances is not chances)
            self.chances, self.risks = chances, risks


class PrefixEvaluator(Held, decided=("corrected", "symbols")):
    """The value of the most probable symbols, read as a prefix term; ``None``
    if their arities form no term.

    Its certificate is a risk account over the symbols. By default each symbol
    is charged its arity risk, plus the rest of its full-decision risk if the
    least-risk valid certificate (``evaluates``) evaluates it (§18.5).
    ``short_circuit=False`` evaluates every symbol, the static account, for
    comparison.

    ``detection`` credits the format's error detection (§19): a single wrong
    arity breaks the parse, so only two arity failures can go unnoticed.
    ``"markov"`` charges half of each symbol's arity risk (no further premise);
    ``"pairs"`` charges the smaller of that and each symbol's share
    ``ρ_k (S − ρ_k) / 2`` of the pairs bound (premise: failures at different
    symbols are not positively correlated). Evaluated symbols are then charged
    only the risk of their decision restricted to their arity group.

    ``decode=True`` corrects instead of refusing (§21): the arity sequence is
    the most probable parseable one under the readings' arity masses, and each
    symbol the most probable class of its decoded arity group, so every reading
    is answered. The certificate decodes the same readings the same way, so the
    answer is exactly the term its bound is about; it then charges the
    posterior probability ``R`` that this arity sequence is wrong, under the
    *calibrated* arity distributions and the format (premise P), shared among
    the symbols in proportion to their posterior arity risks, plus each
    evaluated symbol's restricted risk.

    An optional ``prior(length)`` provider supplies a stable, syntax-constrained
    ``ArityPrior`` over ``vocabulary.order`` for both selection and correction
    risk. Unsupported lengths have no certificate. This path uses full native
    prior decoding and cannot yet be combined with the format-only banded cursor.

    Its ``floor`` (§22.3) bounds every account refinement can still reach
    from the symbols whose readings are fixed: the smaller of their full and
    arity risks (certificate account), their full risks (static account), or
    ``min(S / 2, e₂)`` over them (detection accounts,
    ``NCA.detection_account_mono``). Decoding has only the trivial floor 0,
    since a later climb can change the decoded sequence.
    """

    ranked_readings = True

    def __init__(self, vocabulary: RankedVocabulary, semantics: Semantics, manifest: Manifest,
                 *, evaluates: Evaluates | None = None, short_circuit: bool = True,
                 detection: str = "none", decode: bool = False,
                 band_slack: float | None = None,
                 prior: Callable[[int], ArityPrior | None] | None = None) -> None:
        if band_slack is not None and not 0 < band_slack < 1:
            raise ValueError("band_slack must be strictly between zero and one")
        if prior is not None and (not decode or band_slack is not None):
            raise ValueError("prior requires decoding without banding")
        if detection not in DETECTION:
            raise ValueError(f"detection must be one of {DETECTION}")
        self.vocabulary = vocabulary
        self.semantics = semantics
        self.evaluates = evaluates
        self.prior = prior
        self.band_slack = band_slack
        self.short_circuit = short_circuit
        self.detection = detection
        self.decode = decode
        self.manifest = manifest

    def _arity_prior(self, length: int) -> ArityPrior | None:
        prior = None if self.prior is None else self.prior(length)
        if prior is not None and prior.alphabet != self.vocabulary.order:
            raise ValueError("evaluator prior must use the vocabulary's arity order")
        return prior

    def solve_session(self) -> PrefixEvaluator:
        """Keep one prior per length for an entire selective solve."""
        if self.prior is None:
            return self
        session = copy.copy(self)
        session.prior = lru_cache(maxsize=None)(self.prior)
        return session

    @property
    def settings(self) -> tuple[bool, int, bool, float]:
        """What the kernel is told of this evaluator."""
        return (self.decode, DETECTION.index(self.detection), self.short_circuit and self.evaluates is not None,
                self.band_slack or 0.0)

    def opened(self, prior: ArityPrior | None) -> Any:
        """A new evaluation of the kernel."""
        decode, detection, selective, slack = self.settings
        if prior is not None:
            return _kernel().open_weighed_evaluation(self.vocabulary.class_arities, *prior._tables(), selective)
        return _kernel().open_evaluation(self.vocabulary.class_arities, decode, detection, selective, slack)

    def _scores(self, readings: Sequence[Sequence[float]]) -> tuple[np.ndarray, np.ndarray]:
        """The readings as the kernel takes them, and the weights that rank their classes, if any do."""
        scores, ranks = np.asarray(readings, dtype=np.float64), _ranks(readings)
        if scores.shape != (len(readings), len(self.vocabulary.symbols)) or (ranks is not None and ranks.shape != scores.shape):
            raise ValueError("each reading needs one weight for each symbol")
        return np.ascontiguousarray(scores).reshape(-1), np.empty(0) if ranks is None else ranks.reshape(-1)

    def symbols(self, readings: Sequence[Sequence[float]],
                state: CorrectionState | None = None, *,
                _prior: ArityPrior | None = None) -> list[str]:
        """The symbols read: each one's most probable class, or, when decoding,
        the most probable class within its decoded arity group."""
        if self.prior is not None and _prior is None:
            _prior = self._arity_prior(len(readings))
        if not len(readings) or (self.prior is not None and _prior is None):
            return most_likely(readings, self.vocabulary)
        evaluation = (state or CorrectionState()).evaluation(self, _prior)
        with _refusals():
            return [self.vocabulary.symbols[c] for c in _kernel().evaluation_read(evaluation, *self._scores(readings))]

    def invoke(self, readings: Sequence[Sequence[float]]) -> Any:
        prior = self._arity_prior(len(readings))
        if not len(readings) or (self.prior is not None and prior is None):
            return None
        values: list[Any] = [None] * len(readings)

        def value(position: int, symbol: int, children: list[int]) -> None:
            values[position] = self.semantics(self.vocabulary.symbols[symbol], [values[c] for c in children])

        with _refusals():
            _kernel().evaluation_valued(self.opened(prior), *self._scores(readings), value)
        return values[0]

    def certificate_session(self) -> Callable[..., dict[int, float] | None]:
        """Create certificate state owned by one solve, including its cursor."""
        state = CorrectionState()

        def account(readings: Sequence[Sequence[float]],
                    risk: Callable[[int, Decision], float],
                    distribution: Callable[[int, Decision], torch.Tensor],
                    ) -> dict[int, float] | None:
            return self.certificate(readings, risk, distribution, state)

        return account

    def _risk(self, risk: Callable[[int, Decision], float], rounded: Callable[[Any], float]) -> Callable[[int, int], float]:
        """The risk function by the kernel's numbers of decisions."""
        decision = self.vocabulary.decision
        return lambda position, number: rounded(risk(position, None if number == -2 else decision if number == -1 else decision[number]))

    def _rests_on(self, classes: list[int], weights: list[float], left_out: list[float]) -> tuple[int, ...]:
        assert self.evaluates is not None
        children = parse([self.vocabulary.arities[c] for c in classes])
        assert children is not None
        return tuple(self.evaluates([self.vocabulary.symbols[c] for c in classes], children, weights, left_out))

    def certificate(self, readings: Sequence[Sequence[float]],
                    risk: Callable[[int, Decision], float],
                    distribution: Callable[[int, Decision], torch.Tensor],
                    state: CorrectionState | None = None,
                    ) -> dict[int, float] | None:
        """What each symbol is charged of the bound on the value's error, or ``None`` if the readings
        spell no term, no term has any weight, or the prior has nothing for this length."""
        prior = self._arity_prior(len(readings))
        if not len(readings) or (self.prior is not None and prior is None):
            return None
        state = state or CorrectionState()
        evaluation = state.evaluation(self, prior)
        state.heed(getattr(distribution, "source", distribution), getattr(risk, "source", risk))
        host = (*_chances(distribution, self.vocabulary.decision), self._risk(risk, _above), self._rests_on)
        charges = np.empty(len(readings))
        with _refusals():
            found = _kernel().evaluation_account(evaluation, *self._scores(readings), host, charges)
        return dict(enumerate(charges.tolist())) if found else None

    def floor(self, readings: Sequence[Sequence[float]], risk: Callable[[int, Decision], float],
              fixed: frozenset[int]) -> float:
        """The least that ``certificate`` can still charge while the readings in ``fixed`` stay as they are."""
        evaluation = _kernel().open_evaluation(self.vocabulary.class_arities, *self.settings)
        host = None, None, self._risk(risk, lambda value: _lower_values([value])[0])
        with _refusals():
            return float(_kernel().evaluation_floor(evaluation, np.fromiter(fixed, dtype=np.int64, count=len(fixed)), host))


def _chances(distribution: Callable[[int, Decision], torch.Tensor],
             decision: Decision) -> tuple[Callable[[int, int], int], Callable[[int, int], tuple[float, ...]]]:
    """Each position's revision, -1 where there is none, and the logarithms of its arities' chances."""
    revision, log = getattr(distribution, "revision", None), getattr(distribution, "log", None)

    def chances(position: int, _: int) -> tuple[float, ...]:
        if log is not None:
            return tuple(torch.as_tensor(log(position, decision)).double().tolist())
        return tuple(torch.as_tensor(distribution(position, decision)).double().log().tolist())

    return (lambda position, _: -1 if revision is None else revision(position)), chances


@contextmanager
def _refusals() -> Iterator[None]:
    """Raise what the kernel refuses as a ``ValueError``."""
    try:
        yield
    except _kernel().DecodingError as error:
        raise _native_refusal(error, "format decoding", Malformed="readings and chances must be weights, none of them NaN") from None
    except _kernel().TermHostError:
        raise ValueError("each position needs one chance for each arity, and an account one of its own positions") from None


from nca.prefix.vocabulary import (
    RankedVocabulary as RankedVocabulary,
    _ranks as _ranks,
    most_likely as most_likely,
    arity_masses as arity_masses,
)
