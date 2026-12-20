"""Finite structural causal inference with changing evidence and interventions."""

from __future__ import annotations

from array import array
from collections.abc import Callable
from typing import Any
from math import fsum
from random import Random

from nca.evidence.causes import Causal, CausalQuery, Mechanism, Row, StructureBatch, Structures, Value, Variable, structures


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


def queries() -> tuple[Callable[[], int], Callable[[], None]]:
    """Alternate two query batches; the check compares the latest with independent enumeration."""
    model, schedules = _fixture()
    expected = [_reference(model, schedule) for schedule in schedules]
    batch = model.prepare(dict.fromkeys(model.mechanisms, (0, 1)))
    latest: list[Any] = [None, 0]

    def run() -> int:
        schedule = 1 - latest[1]
        latest[:] = [batch.evaluate(schedules[schedule]), schedule]
        return len(latest[0])

    def check() -> None:
        results, schedule = latest
        for found, correct in zip(results, expected[schedule], strict=True):
            if found.keys() != correct.keys() or any(abs(found[key] - p) > 1e-12 for key, p in correct.items()):
                raise RuntimeError("causal inference disagrees with independent enumeration")

    return run, check


def encoded_queries() -> tuple[Callable[[], int], Callable[[], None]]:
    """Alternate the same batches packed as codes, with masses written into reused buffers."""
    model, schedules = _fixture()
    batch = model.prepare(dict.fromkeys(model.mechanisms, (0, 1)))
    packed = [batch.encode(schedule) for schedule in schedules]
    buffers = [array("d", [0.]) * batch.masses(requests) for requests in packed]
    references = [[result.get(value, -1.) for result in _reference(model, schedule) for value in (0, 1)]
                  for schedule in schedules]
    latest = [0]

    def run() -> int:
        latest[0] = 1 - latest[0]
        batch.evaluate_encoded(packed[latest[0]], buffers[latest[0]])
        return len(schedules[latest[0]])

    def check() -> None:
        found = buffers[latest[0]]
        if any(abs(mass - correct) > 1e-12 for mass, correct in zip(found, references[latest[0]], strict=True)):
            raise RuntimeError("causal inference disagrees with independent enumeration")

    return run, check


def _learning_fixture() -> tuple[Structures, list[list[tuple[Row, tuple[Variable, ...]]]]]:
    domains: dict[Variable, tuple[Value, ...]] = dict.fromkeys(("a", "b", "c", "d"), (0, 1))
    model = Structures(domains, structures(tuple(domains), 1))
    random = Random(28)
    schedules: list[list[tuple[Row, tuple[Variable, ...]]]] = []
    for offset in range(2):
        rows: list[tuple[Row, tuple[Variable, ...]]] = []
        for index in range(256):
            first = random.randrange(2)
            second = first ^ int(random.random() < .2)
            fixed = ("b",) if (index + offset) % 5 == 0 else ()
            if fixed:
                second = (index + offset) % 2
            rows.append(({"a": first, "b": second, "c": second ^ int(random.random() < .25),
                          "d": random.randrange(2)}, fixed))
        schedules.append(rows)
    return model, schedules


def learning() -> Callable[[], int]:
    """Learn successive batches with observational and intervention rows."""
    reference, schedules = _learning_fixture()
    check = reference.prepare()
    learner = reference.prepare()
    for observations in schedules:
        expected = check.learn(observations)
        for row, settings in observations:
            reference.seen(row, settings)
        if any(abs(p - q) > 1e-11 for p, q in zip(expected, reference.weights(), strict=True)):
            raise RuntimeError("structure learning disagrees with sequential reference")
    schedule = 0

    def run() -> int:
        nonlocal schedule
        observations = schedules[schedule]
        weights = learner.learn(observations)
        if abs(fsum(weights) - 1.) > 1e-12:
            raise RuntimeError("structure posterior lost probability mass")
        schedule = 1 - schedule
        return len(observations)

    return run


def encoded_learning() -> Callable[[], int]:
    """Assimilate rows that arrive encoded, with posterior extraction checked at setup."""
    return _encoded_learning(posterior=False)


def flagged_learning() -> Callable[[], int]:
    """Read successive batches of separate domain index and intervention buffers."""
    reference, schedules = _learning_fixture()
    learner = reference.prepare()
    batches = []
    for observations in schedules:
        values = array("q", (int(row[name] == 1) for row, _ in observations for name in reference.domains))
        flags = bytes(name in fixed for _, fixed in observations for name in reference.domains)
        batches.append((values, flags))
        learner.apply_flagged(values, flags)
        for row, fixed in observations:
            reference.seen(row, fixed)
        if any(abs(p - q) > 1e-11 for p, q in zip(learner.weights(), reference.weights(), strict=True)):
            raise RuntimeError("flagged structure learning disagrees with sequential reference")
    schedule = 0

    def run() -> int:
        nonlocal schedule
        learner.apply_flagged(*batches[schedule])
        size = len(schedules[schedule])
        schedule = 1 - schedule
        return size

    return run


def encoded_posterior() -> Callable[[], int]:
    """Include posterior extraction and its normalization check on every encoded batch."""
    return _encoded_learning(posterior=True)


def generated_posterior() -> Callable[[], int]:
    """Update a region-owned learner with the same rows as encoded_posterior."""
    return _encoded_learning(posterior=True, generated=True)


def _encoded_learning(*, posterior: bool, generated: bool = False) -> Callable[[], int]:
    reference, schedules = _learning_fixture()
    learner = StructureBatch.generate(reference.domains, 1) if generated else reference.prepare()
    encoded = [learner.encode(observations) for observations in schedules]
    for records, observations in zip(encoded, schedules, strict=True):
        if posterior:
            weights = learner.learn_encoded(records)
        else:
            learner.apply_encoded(records)
            weights = learner.weights()
        for row, settings in observations:
            reference.seen(row, settings)
        if any(abs(p - q) > 1e-11 for p, q in zip(weights, reference.weights(), strict=True)):
            raise RuntimeError("encoded structure learning disagrees with sequential reference")
    schedule = 0

    def run() -> int:
        nonlocal schedule
        if posterior:
            weights = learner.learn_encoded(encoded[schedule])
            if abs(fsum(weights) - 1.) > 1e-12:
                raise RuntimeError("structure posterior lost probability mass")
        else:
            learner.apply_encoded(encoded[schedule])
        size = len(schedules[schedule])
        schedule = 1 - schedule
        return size

    return run


def _intervention_fixture() -> tuple[Structures, list[list[Row]]]:
    names = ("a", "b", "c", "d")
    domains: dict[Variable, tuple[Value, ...]] = dict.fromkeys(names, (0, 1, 2))
    model = Structures(domains, structures(names, 1))
    random = Random(41)
    for index in range(250):
        first = random.randrange(3)
        second = (first + int(random.random() < .2)) % 3
        row: dict[Variable, Value] = {
            "a": first, "b": second, "c": (second + int(random.random() < .3)) % 3, "d": random.randrange(3),
        }
        model.seen(row, ("a",) if index % 11 == 0 else ())
    settings: list[list[Row]] = []
    for offset in range(2):
        batch: list[Row] = [{}]
        for name in names:
            for value in (0, 1):
                batch.append({name: (value + offset) % 3})
        settings.append(batch)
    return model, settings


def information() -> Callable[[], int]:
    """Alternate nine intervention queries on an installed structure posterior."""
    model, settings = _intervention_fixture()
    reference = [[model.telling(setting) for setting in batch] for batch in settings]
    learner = model.prepare()
    schedule = 0

    def run() -> int:
        nonlocal schedule
        gains = learner.information(settings[schedule])
        if any(abs(p - q) > 1e-12 for p, q in zip(gains, reference[schedule], strict=True)):
            raise RuntimeError("information gain disagrees with the Python reference")
        size = len(gains)
        schedule = 1 - schedule
        return size

    return run


def graph_search() -> Callable[[], int]:
    """Enumerate labeled graphs on five variables with up to two parents."""
    names = ("a", "b", "c", "d", "e")

    def run() -> int:
        graphs = structures(names, 2)
        if len(graphs) != 13956:
            raise RuntimeError("incorrect graph count")
        return len(graphs)

    return run


def graph_installation() -> Callable[[], int]:
    """Generate the same graphs and install their shared learner tables."""
    domains: dict[Variable, tuple[Value, ...]] = dict.fromkeys(("a", "b", "c", "d", "e"), (0, 1))

    def run() -> int:
        learner = StructureBatch.generate(domains, 2)
        count = learner.candidate_count
        if count != 13956:
            raise RuntimeError("incorrect installed candidate count")
        return count

    return run
