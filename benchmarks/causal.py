"""Finite structural causal inference with changing evidence and interventions."""

from __future__ import annotations

from collections.abc import Callable

from nca.evidence.causes import Causal, CausalQuery, Mechanism, Value, Variable


def _fixture() -> tuple[Causal, list[list[CausalQuery]]]:
    def parity(parents: tuple[Value, ...], noise: Value) -> Value:
        return (sum(parent == 1 for parent in parents) + (noise == 1)) % 2

    mechanisms: dict[Variable, Mechanism] = {
        index: Mechanism(tuple(range(max(0, index - 2), index)), {0: .8, 1: .2}, parity)
        for index in range(10)
    }
    queries = [
        [CausalQuery((index * 17) % 10, {2: (index + offset) % 2, 8: index // 2 % 2},
                     {0: index % 2} if index % 3 == 1 else {},
                     {0: index % 2} if index % 3 == 1 else {1: offset} if index % 3 == 2 else {})
         for index in range(16)]
        for offset in range(2)
    ]
    return Causal(mechanisms), queries


def _reference(model: Causal, queries: list[CausalQuery]) -> list[dict[Value, float]]:
    return [
        model.chances(query.variable, given=query.evidence, settings=query.observed)
        if query.observed == query.hypothetical
        else model.would_have(query.variable, seen=query.evidence, settings=query.hypothetical)
        for query in queries
    ]


def queries() -> Callable[[], int]:
    model, schedules = _fixture()
    expected = [_reference(model, schedule) for schedule in schedules]
    batch = model.prepare(dict.fromkeys(model.mechanisms, (0, 1)))
    schedule = 0

    def run() -> int:
        nonlocal schedule
        results = batch.evaluate(schedules[schedule])
        for found, correct in zip(results, expected[schedule], strict=True):
            if found.keys() != correct.keys() or any(abs(found[key] - p) > 1e-12 for key, p in correct.items()):
                raise RuntimeError("causal inference disagrees with independent enumeration")
        schedule = 1 - schedule
        return len(results)

    return run
