"""Replay scaling over task streams with deliberately forgetting proposals.

Each synthetic task has one opaque key/value fact. A supplied dictionary update
is the learner fixture; this measures the retained gate, not learned abstraction
or generalization. Run: python benchmarks/retained_replay.py.

``native`` is a workload for ``episode_cpu.py``: batches of proposals replayed
in Elisa through native route versions (``NativeReplay``), one crossing each.
"""

from __future__ import annotations

import argparse
import cProfile
import json
import os
import random
import statistics
import tempfile
from array import array
from collections.abc import Callable
from itertools import chain
from pathlib import Path
from time import perf_counter

from nca.effects import effect_scope, expert_scope
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryRecord, MemoryStore
from nca.objects import Attestation, digest
from nca.retention import replay_gate
from nca.retention.native import NativeReplay


def measure(tasks: int, seed: int) -> dict[str, float | int]:
    if tasks <= 0:
        raise ValueError("tasks must be positive")
    rng = random.Random(seed)
    facts = [(f"{i}:{rng.getrandbits(64)}", str(rng.getrandbits(64))) for i in range(tasks)]
    model: dict[str, str] = {}
    retained: list[Attestation] = []
    rejected = 0
    scored = 0
    gate_seconds = 0.0
    last_update_seconds = 0.0
    capacity = tasks * 2048
    effects = frozenset({"benchmark.read", "benchmark.write"})
    with tempfile.TemporaryDirectory(prefix="nca-replay-") as directory:
        path = Path(directory) / "memory.sqlite"
        memory = MemoryStore(
            path,
            capacity_bytes=capacity,
            read_effect="benchmark.read",
            write_effect="benchmark.write",
        )
        try:
            with effect_scope(effects), expert_scope(effects):
                for index, (key, label) in enumerate(facts):
                    forgetting = {key: label}
                    preserving = {**model, key: label}

                    def score(identity: str, record: MemoryRecord) -> bool:
                        nonlocal scored
                        scored += 1
                        old_key, old_label = json.loads(record.payload)
                        assert identity == digest({"reader": old_key})
                        return candidate.get(old_key) == old_label

                    start = perf_counter()
                    candidate = forgetting
                    bad = replay_gate(memory, retained, {"benchmark"}, score, max_cases=tasks)
                    assert bad.accepted == (index == 0)
                    rejected += not bad.accepted
                    candidate = preserving
                    good_start = perf_counter()
                    good = replay_gate(memory, retained, {"benchmark"}, score, max_cases=tasks)
                    last_update_seconds = perf_counter() - good_start
                    gate_seconds += perf_counter() - start
                    assert good.accepted
                    model = preserving
                    assert model[key] == label
                    record = MemoryRecord(
                        "case",
                        json.dumps([key, label]).encode(),
                        "benchmark-source@1",
                        float(index),
                    )
                    reference = memory.append(record)
                    retained.append(
                        evaluation(
                            digest({"reader": key}),
                            benchmark((reference,)),
                            (True,),
                            "benchmark",
                            records=(reference,),
                        )
                    )
                used, count = memory.usage()
                assert count == tasks
        finally:
            memory.close()
        memory = MemoryStore(
            path,
            capacity_bytes=capacity,
            read_effect="benchmark.read",
            write_effect="benchmark.write",
        )
        try:
            with effect_scope(effects), expert_scope(effects):
                candidate = model
                assert replay_gate(memory, retained, {"benchmark"}, score, max_cases=tasks).accepted
        finally:
            memory.close()
    assert rejected == tasks - 1
    assert scored == tasks * tasks
    assert all(model[key] == label for key, label in facts)
    ungated = {facts[-1][0]: facts[-1][1]}
    return {
        "gate_seconds": gate_seconds,
        "last_update_seconds": last_update_seconds,
        "cases_evaluated": scored,
        "logical_bytes": used,
        "labels": tasks,
        "bad_rejected": rejected,
        "retained_accuracy": 1.0,
        "ungated_accuracy": sum(ungated.get(key) == label for key, label in facts) / tasks,
    }


def native() -> tuple[Callable[[], int], Callable[[], None]]:
    """Replay 64 proposals a crossing, each changing four of sixteen native routes, 64 retained cases a route, with
    the current versions' answers already known; half the routes are judged by a native judge."""
    routes, per_route, changed, batch = 16, 64, 4, 64
    generator = random.Random(0)
    replay = NativeReplay(capacity=4, max_cases=routes * per_route)
    versions = [replay.library(Path(os.environ[name])) for name in ("NCA_BENCH_EXPERT", "NCA_BENCH_HESITANT")]
    judge = replay.library(Path(os.environ["NCA_BENCH_JUDGE"]))
    for route in range(routes):
        replay.route(versions[route % 2], judge=judge if route % 4 < 2 else None)
        for _ in range(per_route):
            input = bytes(generator.randrange(256) for _ in range(generator.choice((2, 3))))
            label = generator.choice((input[:1], bytes([input[0] ^ 255]), bytes([generator.randrange(256)])))
            replay.retain(route, input, label, passed=generator.random() < 0.5)
    proposals = [{route: versions[1 - route % 2] for route in range(first, first + changed)}
                 for first in range(0, routes, changed)]
    # The first replay of each proposal learns the current versions' answers; the batch must agree with the second.
    for proposal in proposals:
        replay.gate(proposal, max_losses=per_route)
    expected = [(replay.gate(proposal, max_losses=per_route), array("q", (
        count for route in range(routes) for count in replay.tally(route)))) for proposal in proposals]
    if not any(verdict.accepted for verdict, _ in expected) or any(verdict.cases != changed * per_route
                                                                   for verdict, _ in expected):
        raise RuntimeError("the replay workload should replay every case of the changed routes")
    rows = replay.encode([proposals[index % len(proposals)] for index in range(batch)])
    expected_verdicts = array("q", (value for index in range(batch) for value in (
        expected[index % len(proposals)][0].accepted, expected[index % len(proposals)][0].cases,
        expected[index % len(proposals)][0].calls)))
    expected_tallies = array("q", chain.from_iterable(expected[index % len(proposals)][1] for index in range(batch)))
    verdicts, tallies = array("q", bytes(8 * len(expected_verdicts))), array("q", bytes(8 * len(expected_tallies)))

    def run() -> int:
        return replay.replay_encoded(rows, verdicts, tallies, max_losses=per_route)

    def check() -> None:
        if verdicts != expected_verdicts or tallies != expected_tallies:
            raise RuntimeError("unexpected result from native replay")

    return run, check


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=int, nargs="+", default=[8, 32, 128])
    parser.add_argument("--seeds", type=int, nargs="+", default=[3671, 3672, 3673])
    parser.add_argument("--profile", action="store_true")
    args = parser.parse_args()
    if any(tasks <= 0 for tasks in args.tasks):
        parser.error("task counts must be positive")
    for tasks in args.tasks:
        samples = [measure(tasks, seed) for seed in args.seeds]
        print(
            json.dumps(
                {
                    "tasks": tasks,
                    "seeds": args.seeds,
                    "samples": samples,
                    "timing": {
                        key: {
                            "mean_seconds": statistics.mean(
                                float(sample[key]) for sample in samples
                            ),
                            "stdev_seconds": statistics.stdev(
                                float(sample[key]) for sample in samples
                            )
                            if len(samples) > 1
                            else 0.0,
                        }
                        for key in ("gate_seconds", "last_update_seconds")
                    },
                }
            )
        )
    if args.profile:
        cProfile.runctx(
            "measure(max(args.tasks), args.seeds[0])", globals(), locals(), sort="cumtime"
        )


if __name__ == "__main__":
    main()
