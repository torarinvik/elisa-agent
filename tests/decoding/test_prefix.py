"""Prefix terms over a ranked vocabulary that no domain defines."""

from collections.abc import Sequence

import numpy as np
import pytest

pytest.importorskip("torch")

import torch

from nca import prefix
from nca.abi import Contract, Manifest
from nca.ladder import Distribution
from nca.prefix import CorrectionState, PrefixEvaluator, RankedVocabulary

# Arities 0, 2 and 3: not the consecutive 0, 1, 2 of any existing domain.
TERMS = RankedVocabulary(("one", "two", "add", "sum3"), (0, 0, 2, 3))


def value(symbol: str, children: Sequence[int]) -> int:
    return {"one": 1, "two": 2}.get(symbol, sum(children))


def evaluator(**options: object) -> PrefixEvaluator:
    manifest = Manifest("test.terms", "1.0.0", Contract(("seq[test.symbol.v1]",), "test.int.v1"))
    return PrefixEvaluator(TERMS, value, manifest, **options)


def readings(symbols: Sequence[str], noise: float = 0.0) -> list[tuple[float, ...]]:
    rows = []
    for symbol in symbols:
        row = np.full(len(TERMS.symbols), noise)
        row[TERMS.index(symbol)] = 1.0
        rows.append(tuple((row / row.sum()).tolist()))
    return rows


def test_vocabulary_groups_by_arity_position() -> None:
    assert TERMS.order == (0, 2, 3)
    assert TERMS.decision == ((0, 1), (2,), (3,))
    assert TERMS.group(3) == (3,)
    assert TERMS.class_groups.tolist() == [0, 0, 1, 2]
    with pytest.raises(ValueError):
        RankedVocabulary(("a", "a"), (0, 0))
    with pytest.raises(ValueError):
        RankedVocabulary(("a",), (-1,))


def test_arity_masses_use_group_positions() -> None:
    rows = readings(["sum3", "one", "add", "two", "one", "two"], noise=0.1)
    masses = prefix.arity_masses(rows, TERMS)
    expected = [[r[0] + r[1], r[2], r[3]] for r in rows]
    np.testing.assert_allclose(masses, expected, rtol=1e-15)


@pytest.mark.parametrize("decode", [False, True])
def test_terms_are_read_and_evaluated_with_supplied_semantics(decode: bool) -> None:
    term = ["sum3", "one", "add", "two", "one", "two"]
    assert evaluator(decode=decode).invoke(readings(term, noise=0.05)) == 1 + (2 + 1) + 2
    assert evaluator(decode=decode).symbols(readings(term, noise=0.05)) == term


def test_decoding_corrects_an_unparseable_reading() -> None:
    rows = readings(["add", "one", "two"], noise=0.05)
    rows[0] = (0.05, 0.05, 0.40, 0.50)  # "sum3" is likelier but leaves a child missing.
    assert evaluator().invoke(rows) is None
    assert evaluator(decode=True).invoke(rows) == 3


def test_without_a_certificate_rule_every_symbol_is_evaluated() -> None:
    term = ["add", "one", "two"]
    risks = {None: 0.3, TERMS.decision: 0.1}

    def risk(k: int, decision: object) -> float:
        return risks[decision] if decision in risks else 0.05

    account = evaluator().certificate(readings(term), risk, lambda k, d: None)
    assert account == {0: 0.3, 1: 0.3, 2: 0.3}
    assert evaluator().floor(readings(term), risk, frozenset({0, 1})) == pytest.approx(0.6)
    with pytest.raises(ValueError):
        evaluator(detection="unknown")


@pytest.mark.parametrize("arities", [(0, 0, 2, 3), (0, 1, 2, 0)])
@pytest.mark.parametrize("band_slack", [None, 1e-9])
def test_a_correction_session_follows_changed_readings(band_slack: float | None, arities: tuple[int, ...]) -> None:
    vocabulary = RankedVocabulary(TERMS.symbols, arities)
    manifest = Manifest("test.terms", "1.0.0", Contract(("seq[test.symbol.v1]",), "test.int.v1"))
    terms = PrefixEvaluator(vocabulary, value, manifest, decode=True, band_slack=band_slack)
    generator, state = np.random.default_rng(5), CorrectionState()
    rows = generator.dirichlet(np.full(4, 0.5), size=9)
    masses, versions = generator.dirichlet(np.ones(3), size=9), [0] * 9
    distribution = Distribution(lambda k, _: torch.tensor(masses[k]), versions.__getitem__)
    for _ in range(12):
        kept = terms.certificate(rows, lambda k, _: 0.0, distribution, state)
        fresh = terms.certificate(rows, lambda k, _: 0.0, distribution)
        assert terms.symbols(rows, state) == terms.symbols(rows)
        # Which position carries how much may be some steps old, but not the risk they share.
        assert kept is not None and fresh is not None
        assert sum(kept.values()) == pytest.approx(sum(fresh.values()), abs=1e-8)
        k = int(generator.integers(9))
        rows[k], masses[k] = generator.dirichlet(np.full(4, 0.5)), generator.dirichlet(np.ones(3))
        versions[k] += 1


@pytest.mark.parametrize("decode", [False, True])
def test_what_a_caller_raises_comes_through_and_leaves_no_account_behind(decode: bool) -> None:
    subject = evaluator(decode=decode)
    rows = readings(["add", "one", "two"], 0.1)
    masses = prefix.arity_masses(rows, TERMS)
    failing: list[str] = []

    def fails_at(place: str) -> None:
        if place in failing:
            raise KeyError(place)

    def risk(position: int, decision: object) -> float:
        fails_at("risk")
        return 0.01

    def chances(position: int, decision: object) -> torch.Tensor:
        fails_at("chances")
        return torch.from_numpy(np.asarray(masses))[position]

    distribution = Distribution(chances, lambda position: 0)
    expected = subject.certificate(rows, risk, distribution)
    for place in ("risk", "chances") if decode else ("risk",):
        state = CorrectionState()
        failing[:] = [place]
        with pytest.raises(KeyError, match=place):
            subject.certificate(rows, risk, distribution, state)
        failing.clear()
        assert subject.certificate(rows, risk, distribution, state) == expected

    def refuses(symbol: str, children: Sequence[int]) -> int:
        raise KeyError(symbol)

    subject.semantics = refuses
    with pytest.raises(KeyError, match="two"):
        subject.invoke(rows)
