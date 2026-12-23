"""The compiled functions of retention and of competing explanations against the same ones in Python."""
from __future__ import annotations

import math
import random
from array import array

import pytest

from nca import native
from nca.evidence import reference as weighing
from nca.retention import reference

kernel, stats, pages = (native.load(name) for name in ("retaining", "stats", "indexed_pages"))
pytestmark = pytest.mark.skipif(None in (kernel, stats, pages), reason="the retention kernels are not built")
SEEDS = range(30)


@pytest.mark.parametrize("seed", SEEDS)
def test_pools_draw_the_same_cases(seed: int) -> None:
    draw = random.Random(seed)
    state = array("I", random.Random(seed).getstate()[1])
    terms = draw.choice([0.5, 0.8]), 0.5, draw.choice([40, 400]), state
    pools = [(kernel, kernel.open_pools(*terms)), (reference, reference.open_pools(*terms))]
    right = {(route, case): draw.randrange(2) for route in range(4) for case in range(60)}
    for _ in range(60):
        routes = array("q", draw.sample(range(4), draw.randint(1, 4)))
        if draw.random() < 0.5:
            chosen = [draw.sample(range(60), draw.randrange(12)) for _ in routes]
            ends = array("q", [sum(map(len, chosen[:place + 1])) for place in range(len(chosen))])
            numbers = array("q", [case for cases in chosen for case in cases])
            marks = bytearray(right[route, case] ^ (draw.random() < 0.002)
                              for route, cases in zip(routes, chosen, strict=True) for case in cases)
            refusals = []
            for functions, kept in pools:
                try:
                    functions.admit(kept, routes, ends, numbers, marks)
                    refusals.append(None)
                except functions.PoolError as error:
                    refusals.append(error.variant)
            assert refusals[0] == refusals[1]
        elif draw.random() < 0.6:
            assert len({str(functions.draw(kept, routes)) for functions, kept in pools}) == 1
        else:
            gone, known = array("q", draw.sample(range(70), 9)), len(pools[1][1].pools)
            lost = [array("q", bytes(8 * known)) for _ in pools]
            for (functions, kept), counts in zip(pools, lost, strict=True):
                functions.withdraw(kept, gone, counts)
            assert lost[0] == lost[1]
        for route in range(4):
            sizes = kernel.pool_sizes(pools[0][1], route)
            assert sizes == reference.pool_sizes(pools[1][1], route)
            for read in ("pool_cases", "pool_marks"):
                assert len({str(list(getattr(functions, read)(kept, route, 0, max(sum(sizes), 0))))
                            for functions, kept in pools}) == 1
        assert sorted(kernel.pool_numbers(pools[0][1])) == sorted(reference.pool_numbers(pools[1][1]))


@pytest.mark.parametrize("seed", SEEDS)
def test_readiness_and_reasons_agree(seed: int) -> None:
    draw = random.Random(seed)
    terms = draw.choice([0.5, 0.7]), 0.2, draw.choice([0.0, 0.1]), draw.choice([0.1, 0.5, 1.0])
    levels = {"low": 0.2, "nearly": 0.8, "half": draw.random(), "delta": 0.05}
    fields = [(functions, functions.open_plasticity(*terms), functions.open_cases(draw_latest, **levels),
               functions.open_due(2)) for draw_latest in [draw.choice([1, 5, 30])] for functions in (kernel, reference)]
    failing = [draw.random() for _ in range(3)]
    for _ in range(150):
        key, surprise, stability = draw.randrange(3), draw.random(), draw.choice([0.0, draw.random()])
        failed, familiar, other = draw.random() < failing[key], draw.random() < 0.5, draw.choice([-1.0, 0.1, 0.9])
        failing[key] = draw.random() if draw.random() < 0.02 else failing[key]
        told = []
        for functions, field, cases, due in fields:
            functions.observe(field, key, surprise, stability)
            functions.note_case(cases, key, failed, familiar)
            shown = functions.shown_cases(cases, key) | {"elsewhere": other}
            why = functions.reason(shown, levels)
            told.append([functions.plasticity_of(field, key), functions.allocate(field, 1000), shown, why,
                         functions.note_due(due, key, why > 4)])
            if surprise > 0.99:
                functions.settle(field, key)
                functions.settle_cases(cases, key)
                functions.settle_due(due, key)
        assert told[0] == told[1]


@pytest.mark.parametrize("seed", SEEDS)
def test_refusals_are_forgotten_alike(seed: int) -> None:
    draw = random.Random(seed)
    most = draw.choice([1, 3, 10])
    held = [(functions, functions.open_refusals(most)) for functions in (pages, reference)]
    for step in range(300):
        key, choice = draw.randbytes(draw.randrange(2)) + bytes([draw.randrange(4)]), draw.random()
        told = []
        for functions, kept in held:
            if choice < 0.5:
                functions.note_refusal(kept, key, b"record %d" % step)
            told.append([functions.use_refusal(kept, key) if choice > 0.8 else None,
                         functions.drop_refusal(kept, key) if 0.7 < choice < 0.8 else None,
                         bytes(functions.refusal_record(kept, key)), [bytes(name) for name in functions.refusal_keys(kept)]])
        assert told[0] == told[1] and len(told[0][3]) <= most


@pytest.mark.parametrize("seed", SEEDS)
def test_explanations_weigh_the_same(seed: int) -> None:
    draw = random.Random(seed)
    logs = array("d", [math.log(0.25)] * 4)
    share = draw.choice([0.0, 0.1])
    held = [(functions, functions.open_explanations(share, logs)) for functions in (stats, weighing)]
    for _ in range(100):
        count, choice = len(weighing.explanation_weights(held[1][1])), draw.random()
        likely = array("d", [draw.choice([-math.inf, -draw.random() * 5, -1.0]) for _ in range(count)])
        told = []
        for functions, kept in held:
            places = array("q", [0, 0])
            if choice < 0.6:
                functions.explanations_spread(kept)
                try:
                    told.append([functions.explanations_observe(kept, likely, places), *places])
                except functions.ExplanationError:
                    told.append(None)
            elif choice < 0.8 or count == 1:
                functions.explanations_propose(kept, choice)
            else:
                functions.explanations_drop(kept, 1 + int(choice * 100) % (count - 1))
            told.append([functions.explanation_best(kept), functions.explanations_lightest(kept),
                         functions.explanation_weights(kept)])
        assert told[:len(told) // 2] == told[len(told) // 2:]
