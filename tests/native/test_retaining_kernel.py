"""The compiled functions of retention and of competing explanations against the same ones in Python."""
from __future__ import annotations

import math
import random
from array import array
from collections.abc import Callable, Iterable
from itertools import accumulate

import pytest

from nca import native
from nca.retention.sampled import packed
import retaining_reference as reference
import weighing_reference as weighing

kernel, stats = (native.load(name) for name in ("retaining", "stats"))
pytestmark = pytest.mark.skipif(None in (kernel, stats), reason="the retention kernels are not built")
SEEDS = range(30)


def named(numbers: Iterable[int]) -> tuple[bytes, array[int]]:
    return packed(map(str, numbers))


def refusal(call: Callable[[], None], kind: type[Exception]) -> str | None:
    try:
        call()
    except kind as error:
        return error.variant
    return None


@pytest.mark.parametrize("seed", SEEDS)
def test_pools_draw_the_same_cases(seed: int) -> None:
    draw = random.Random(seed)
    terms = draw.choice([0.5, 0.8]), 0.5, draw.choice([40, 400]), seed
    pools, gate = reference.open_pools(*terms), kernel.open_gate(*terms)
    right = {(route, case): draw.randrange(2) for route in range(4) for case in range(60)}
    for _ in range(60):
        routes = draw.sample(range(4), draw.randint(1, 4))
        if draw.random() < 0.5:
            chosen = [draw.sample(range(60), draw.randrange(12)) for _ in routes]
            ends = array("q", accumulate(map(len, chosen)))
            numbers = [case for cases in chosen for case in cases]
            marks = bytes(right[route, case] ^ (draw.random() < 0.002)
                          for route, cases in zip(routes, chosen, strict=True) for case in cases)
            refusals = [refusal(lambda: reference.admit(pools, routes, ends, numbers, marks), reference.PoolError),
                        refusal(lambda: kernel.gate_add(gate, *named(routes), ends, *named(numbers), marks), kernel.SampledGateError)]
            assert refusals[0] == refusals[1]
        elif draw.random() < 0.6:
            asked: list[tuple[str, str, bool]] = []
            found = kernel.gate_decide(gate, lambda *case: asked.append(case) or len(asked) % 7 == 0, *named(routes))
            expected = reference.draw(pools, routes)
            assert (found["decision"], found["cases"]) == (expected["decision"], expected["cases"])
            if expected["decision"] < 0:
                assert not asked
                assert [lost < 0 for lost in found["losses"]] == [max(reference.pool_sizes(pools, route)[1], 0) < found["cases"] for route in routes]
            else:
                drawn = [(route, reference.pool_sizes(pools, route)[0] - found["cases"]) for route in routes]
                assert asked == [(str(route), str(case), bool(bit)) for route, first in drawn
                                 for case, bit in zip(reference.pool_cases(pools, route, first, found["cases"]),
                                                      reference.pool_marks(pools, route, first, found["cases"]), strict=True)]
                assert sum(found["losses"]) == len(asked) // 7
        else:
            gone, lost = draw.sample(range(70), 9), array("q", bytes(8 * len(pools.pools)))
            reference.withdraw(pools, gone, lost)
            assert list(kernel.gate_withdraw(gate, *named(gone))) == list(lost)
        if draw.random() < 0.1:
            gate = kernel.gate_resumed(kernel.gate_saved(gate))
        assert kernel.gate_routes(gate) == list(map(str, pools.pools))
        for route in range(4):
            drawn, unused = (max(size, 0) for size in reference.pool_sizes(pools, route))
            cases = list(map(str, reference.pool_cases(pools, route, 0, drawn + unused)))
            assert kernel.gate_drawn(gate, str(route)) == cases[:drawn] and kernel.gate_unused(gate, str(route)) == cases[drawn:]
            assert kernel.gate_remaining(gate, str(route)) == unused and kernel.gate_knows(gate, str(route)) == (route in pools.pools)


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
def test_explanations_weigh_the_same(seed: int) -> None:
    draw = random.Random(seed)
    share, room = draw.choice([0.0, 0.1]), draw.choice([0, 3, 5])
    held = [(functions, functions.open_explanations(array("d", [0.25] * 3), share, room) if seed % 2 else
             functions.open_even_explanations(seed % 3, 0.1, share, room)) for functions in (stats, weighing)]
    for _ in range(100):
        numbers, choice = weighing.explanation_numbers(held[1][1]), draw.random()
        likely = array("d", [draw.choice([-math.inf, -draw.random() * 5, -1.0]) for _ in numbers])
        told = []
        for functions, kept in held:
            if choice < 0.6:
                functions.explanations_spread(kept)
                try:
                    told.append(functions.explanations_observe(kept, likely))
                except functions.ExplanationError:
                    told.append(None)
                    functions.explanations_miss(kept)
            elif choice < 0.8 or len(numbers) == 1:
                told.append(functions.explanations_propose(kept, choice))
            else:
                told.append(functions.explanations_drop(kept, numbers[1 + int(choice * 100) % (len(numbers) - 1)]))
            told.append([functions.explanation_best(kept), functions.explanation_numbers(kept), functions.explanation_logs(kept),
                         functions.explanation_weights(kept), functions.explanation_revisions(kept),
                         functions.explanations_observed(kept), functions.explanations_surprise(kept)])
        assert told[:len(told) // 2] == told[len(told) // 2:]
