"""Experiments that tell rules apart (THEORY §65).

A rule gives each test an outcome. ``fitting`` keeps, of the rules that could hold, those agreeing with
what the tests made have shown (65.1: the true rule is kept; 65.2: one rule left is the true rule), and
``splitting`` chooses the next test as the one whose largest part of the rules still fitting is smallest
(65.3). The caller supplies the rules, as given or as counted from experience, and what a test and an
outcome are; an empty list from ``fitting`` says the rules supplied are short of the one that holds (65.4).
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from itertools import chain
from math import isfinite
from typing import TypeVar

from nca import native

Test = TypeVar("Test", bound=Hashable)
Outcome = TypeVar("Outcome", bound=Hashable)
Rule = Mapping[Test, Outcome]


def fitting(rules: Iterable[Rule[Test, Outcome]], shown: Mapping[Test, Outcome]) -> list[Rule[Test, Outcome]]:
    """The rules that give every test made the outcome it showed."""
    offered = list(rules)
    if not offered or not shown:
        return offered
    kept = native.required("judging").fitting_rules(*_table(offered, shown, shown.values()))
    return [rule for rule, fits in zip(offered, kept, strict=True) if fits]


def _table(rules: Sequence[Rule[Test, Outcome]], tests: Iterable[Test],
           shown: Iterable[Outcome] = ()) -> tuple[array[int], array[int]]:
    """The rules' outcomes by number, a row for each rule, and the numbers of the outcomes shown."""
    numbers: dict[Outcome, int] = {}
    seen = array("q", (numbers.setdefault(outcome, len(numbers)) for outcome in shown))
    asked = list(tests)
    return array("q", (numbers.setdefault(rule[test], len(numbers)) for rule in rules for test in asked)), seen


def splitting(rules: Sequence[Rule[Test, Outcome]], tests: Iterable[Test]) -> Test | None:
    """The test whose largest part of ``rules`` is smallest, the first of those that tie; nothing where there
    is no test or no test tells any two of the rules apart."""
    asked = list(tests)
    if not rules or not asked:
        return None
    best = native.required("judging").splitting_test(_table(rules, asked)[0], len(asked))
    return None if best < 0 else asked[best]


def expected_test_gain(
    prior: Sequence[float],
    likelihoods: Sequence[Sequence[float]],
    continuation: Callable[[tuple[float, ...]], float],
    opportunities: int,
    price: float,
) -> float:
    """Net expected value of one observation over repeated future opportunities.

    Each hypothesis has a prior probability and a distribution over the same
    possible observations. The caller values its best continuation at each
    posterior, in reward per remaining opportunity. Price is paid once.
    Observations of zero predictive probability never reach the callback.
    """
    belief = tuple(prior)
    width = len(likelihoods[0]) if likelihoods else 0
    if len(likelihoods) != len(belief) or any(len(row) != width for row in likelihoods):
        raise ValueError("expected one observation distribution per prior hypothesis over a common observation space")
    if opportunities < 0 or not isfinite(price) or price < 0:
        raise ValueError("expected nonnegative opportunities and a finite nonnegative price")
    kernel = native.required("judging")
    try:
        rows = kernel.test_posteriors(array("d", belief), array("d", chain.from_iterable(likelihoods)), width)
    except kernel.EvidenceError as error:
        raise ValueError("expected probability distributions") from error
    if not opportunities:
        return -price
    stride = len(belief) + 1
    before = continuation(belief)
    after = array("d", (continuation(tuple(rows[at + 1:at + stride])) for at in range(0, len(rows), stride)))
    return kernel.test_gain(array("d", rows[::stride]), after, before, opportunities, price)
