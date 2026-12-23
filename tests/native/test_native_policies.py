"""Policies of refining computed natively against the Python that did it before (§17.6, §22.4)."""

from __future__ import annotations

import math
import random
from types import SimpleNamespace

import pytest
from reference import policies as reference
from repeated import growth

from nca import native
from nca.refinement import policies
from nca.refinement.policies import State

pytestmark = pytest.mark.skipif(native.load("policies") is None, reason="needs the native policies kernel")
EXTREMES = (0.0, -0.0, 1e-320, 5e-324, 1e-300, 1.7e308, math.inf, math.nan, -1.0)


def state(source: random.Random) -> State:
    def number() -> float:
        return source.choice(EXTREMES) if source.random() < .15 else source.choice((1.0, .5)) * 10 ** source.uniform(-6, 2)
    return State(number(), number(), source.uniform(0, 9))


def test_stopping_rules_abstain_where_the_reference_does() -> None:
    stopped = 0
    for seed in range(1500):
        source = random.Random(seed)
        runs = [([state(source) for _ in range(source.randrange(6))], source.random() < .4, source.uniform(0, 20)) for _ in range(source.randrange(12))]
        delta, lam = source.choice((0.0, .01, .3, 5e-324, 1e300, math.inf)), source.choice((0.0, .01, .1, 1.0))
        width, open_charge = source.choice((.25, 1.0, .03, 1e-300, 1e300)), source.random() < .5
        rules = [module.stopping_rule(runs, delta, lam, width, open_charge=open_charge) for module in (policies, reference)]
        for one in [*(one for trace, _, _ in runs for one in trace), *(state(source) for _ in range(5))]:
            assert rules[0](one) == rules[1](one), (seed, one)
            stopped += rules[0](one)
    assert stopped > 500


def test_runs_are_read_from_any_sequence_and_refused_where_they_are_not_numbers() -> None:
    trace = [State(.5, .1, 1.0), State(.05, .1, 2.0)]
    rules = [policies.stopping_rule(runs, .01, 1.0) for runs in ([(trace, False, 9.0)], (((*trace,), 0, 9),))]
    assert [rule(one) for rule in rules for one in trace] == [True] * 4
    for run in ((trace, "no", 9.0), ([("low", .1, 1.0)], False, 9.0), (5, False, 9.0)):
        with pytest.raises(TypeError):
            policies.stopping_rule([run], .01, 1.0)  # type: ignore[list-item]


def test_the_next_item_is_that_of_the_reference() -> None:
    for seed in range(5000):
        source = random.Random(seed)
        prices = [source.choice((0.0, 1.0, 3.0, .1, .3, 5e-324, 1e308, source.random())) for _ in range(source.randint(1, 6))]
        ladders = [[SimpleNamespace(cost=1.0), SimpleNamespace(cost=price)] for price in prices]
        charges = {item: source.choice((0.0, price, 3 * price, price * .1, 1e308, source.random())) for item, price in enumerate(prices)}
        charges = {item: min(charge, 1.7e308) for item, charge in charges.items()}
        open_ = sorted(source.sample(range(len(prices)), source.randint(1, len(prices))))
        assert (policies._cost_aware_choice(open_, charges, ladders, [0] * len(prices))
                == reference._cost_aware_choice(open_, charges, ladders, [0] * len(prices))), seed


def test_policies_are_declared_safe_as_the_reference_does() -> None:
    lengths = set()
    for seed in range(3000):
        source = random.Random(seed)
        audits = [(answered, source.randint(0, min(answered, 6))) for answered in (source.choice((0, 5, 90, 400, 3000)) for _ in range(source.randrange(8)))]
        delta, alpha = source.choice((0.0, .01, .05, .3, 1.0, math.nan)), source.choice((.001, .05, .5))
        order = source.choice((None, source.sample(range(len(audits)), source.randint(0, len(audits)))))
        found = policies.certify(audits, delta, alpha, order)
        assert found == reference.certify(audits, delta, alpha, order), seed
        assert policies.certification_order(audits, alpha) == reference.certification_order(audits, alpha), seed
        lengths.add(len(found))
    assert len(lengths) > 4
    for audits, alpha in (([(3, 4)], .1), ([(3, -1)], .1), ([(3, 1)], 0.0), ([(3, 1)], 1.0)):
        for module in (policies, reference):
            with pytest.raises(ValueError):
                module.certify(audits, .1, alpha)


def test_repeated_rules_keep_nothing() -> None:
    setup = """
from nca.refinement.policies import State, stopping_rule
runs = [([State(10.0 ** -place, .1, 1.0) for place in range(50)], True, 3.0)] * 5
"""
    assert growth(setup, "stopping_rule(runs, .01, .1)", 300, 6000) < .1
