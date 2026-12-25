"""The library reads terms and accounts for their risk as `PrefixEvaluator` does between solves and within one (§21, §27)."""

import ctypes
import math
import os
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import Any

import numpy as np
import pytest
import torch

from nca.abi import Manifest
from nca.ladder import Decision, Distribution, RankedReading
from nca.prefix import CorrectionState, PrefixEvaluator, RankedVocabulary
from nca.priors import ArityPrior, format_sequence_risk, height_prior

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")

EMPTY = 129
SYMBOLS = ("one", "leaf", "two", "nil", "other")
Handle = ctypes.c_size_t


@pytest.fixture(scope="module")
def library(agent_library: Path) -> ctypes.CDLL:
    return ctypes.CDLL(str(agent_library / f"libelisa_agent.{'dylib' if sys.platform == 'darwin' else 'so'}"))


def view(values: Any) -> tuple[ctypes.c_void_p, Handle]:
    values = np.asarray(values)
    assert values.flags.c_contiguous and values.dtype in (np.float64, np.int64)
    return values.ctypes.data_as(ctypes.c_void_p), Handle(values.size)  # This pointer keeps the array alive.


class Reading:
    """A reader and a correction of the library, over one vocabulary."""

    def __init__(self, library: ctypes.CDLL, vocabulary: RankedVocabulary, slack: float, prior: ArityPrior | None) -> None:
        self.library, self.vocabulary = library, vocabulary
        self.reader, self.correction, automaton = Handle(), Handle(), Handle()
        if prior is not None:
            alphabet, transitions, weights, final = (np.asarray(table) for table in prior._tables()[:4])
            assert library.elisa_agent_automaton_open(
                *view(alphabet), *view(transitions), *view(weights), *view(final), ctypes.c_int64(prior.start),
                ctypes.byref(automaton), Handle(1)) == 0
        order = np.asarray(vocabulary.order, dtype=np.int64)
        for name, classes, handle in (("reader", vocabulary.class_arities, self.reader), ("correction", order, self.correction)):
            assert getattr(library, f"elisa_agent_{name}_open")(
                *view(classes), ctypes.c_double(slack), automaton, ctypes.byref(handle), Handle(1)) == 0
        library.elisa_agent_automaton_close(automaton)

    def close(self) -> None:
        self.library.elisa_agent_reader_close(self.reader)
        self.library.elisa_agent_correction_close(self.correction)

    def read(self, scores: np.ndarray, ranks: np.ndarray) -> tuple[bool, list[str]]:
        classes = np.empty(len(scores), dtype=np.int64)
        status = self.library.elisa_agent_reader_read(self.reader, *view(scores), *view(ranks), *view(classes))
        assert status in (0, EMPTY)
        return status == 0, [self.vocabulary.symbols[c] for c in classes]

    def account(self, log_rows: np.ndarray, arities: Sequence[int], within: np.ndarray) -> list[float] | None:
        shares, risk = np.empty(len(arities)), np.empty(1)
        status = self.library.elisa_agent_correction_account(
            self.correction, *view(log_rows), *view(np.asarray(arities, dtype=np.int64)), *view(shares), *view(risk))
        assert status in (0, EMPTY)
        if status == EMPTY:
            return None
        assert math.fsum(shares) >= risk[0]
        assert self.library.elisa_agent_risks_add(*view(shares), *view(within), *view(shares)) == 0
        return list(shares)


@pytest.mark.parametrize("slack", [None, 1e-6, 0.05])
@pytest.mark.parametrize("bounded", [False, True])
@pytest.mark.parametrize("arities", [(1, 0, 2, 0, 1), (3, 0, 2, 0, 3)])
@pytest.mark.parametrize("seed", range(6))
def test_reads_and_accounts_as_the_evaluator_does(library: ctypes.CDLL, slack: float | None, bounded: bool, arities: tuple[int, ...],
                                              seed: int) -> None:
    vocabulary = RankedVocabulary(SYMBOLS, arities)
    if bounded and (slack is not None or vocabulary.order != (0, 1, 2)):
        pytest.skip("this prior is over arities 0, 1 and 2, without a band")
    generator = np.random.default_rng([seed, 41])
    length = int(generator.integers(1, 30))
    length += 1 - length % 2
    prior = height_prior(5) if bounded else None
    evaluator = PrefixEvaluator(vocabulary, lambda symbol, values: None, Manifest("term", ("rows",), "value"),
                                decode=True, band_slack=slack, prior=None if prior is None else lambda _: prior)
    state = CorrectionState()
    scores = generator.dirichlet(np.full(5, 0.3), size=length)
    ranks, masses = generator.uniform(size=(length, 5)), generator.dirichlet(np.full(3, 0.3), size=length)
    within, versions = generator.uniform(0, 1e-3, size=length), [0] * length
    distribution = Distribution(lambda k, _: torch.tensor(masses[k]), versions.__getitem__)
    reading = Reading(library, vocabulary, slack or 0.0, prior)

    def risk(k: int, _: Decision) -> float:
        return float(within[k])

    for step in range(40):
        for k in generator.integers(length, size=int(generator.integers(0, 3))) if step else ():
            scores[k] = generator.dirichlet(np.full(5, 0.3))
            masses[k] = generator.dirichlet(np.full(3, 0.3))
            versions[k] += 1
        ranked = [RankedReading(tuple(row), tuple(ranks[k])) for k, row in enumerate(scores.tolist())]
        decoded, symbols = reading.read(scores, ranks)
        assert symbols == evaluator.symbols(ranked, state) and decoded
        expected = evaluator.certificate(ranked, risk, distribution, state)
        with np.errstate(divide="ignore"):
            found = reading.account(np.log(masses), [vocabulary.arity(symbol) for symbol in symbols], within)
        assert (found is None) == (expected is None)
        if found is not None and expected is not None:
            assert found == pytest.approx(list(expected.values()), rel=1e-12, abs=1e-14)
    reading.close()


def test_a_long_sequence_is_accounted_for_without_keeping_every_sum(library: ctypes.CDLL) -> None:
    generator, length = np.random.default_rng(3), 3001
    vocabulary = RankedVocabulary(SYMBOLS, (1, 0, 2, 0, 1))
    # A chain of branches that each close at once: 2 0 2 0 ... 0.
    arities = [2, 0] * (length // 2) + [0]
    log_rows = np.log(generator.dirichlet(np.ones(3), size=length) * 0.01 + 0.99 * np.eye(3)[arities])
    reading = Reading(library, vocabulary, 0.0, None)
    for _ in range(2):
        expected = format_sequence_risk(log_rows, vocabulary.order, arities)
        shares = reading.account(log_rows, arities, np.zeros(length))
        assert shares is not None and math.fsum(shares) == pytest.approx(expected, rel=1e-9)
        log_rows[7] = np.log(generator.dirichlet(np.ones(3)))
    reading.close()
