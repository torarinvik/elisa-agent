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

from nca.abi import Contract, Manifest, Message
from nca.effects import effect_scope, expert_scope
from nca.episodes import GraphSession, Packed, PortExpert, PreparedGraph
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryRecord, MemoryStore
from nca.objects import Attestation, digest
from nca.retention import replay_gate
from nca.retention.graph import GraphReplayVerdict, PreparedGraphReplay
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



class _ReplayExpert:
    """A typed registration for a benchmark library, with no host callback."""

    def __init__(self, source: str, target: str) -> None:
        self.manifest = Manifest(f"read-{source}-{target}", "1", Contract((source,), target), effects=frozenset())

    @property
    def identity(self) -> str:
        return self.manifest.ref

    def invoke(self, *args: object, **kwargs: object) -> Message:
        raise RuntimeError("graph replay must use the installed native implementation")


def _composed_replay(native_gate: bool) -> tuple[Callable[[], int], Callable[[], None]]:
    count = 1024
    implementation = PortExpert(Path(os.environ["NCA_BENCH_PORTS"]))

    def compile_graph(types: tuple[str, ...]) -> PreparedGraph:
        entries = [(_ReplayExpert(source, target), implementation) for source, target in zip(types, types[1:])]
        session = GraphSession(entries, ["input"], ["output"])
        handle = session.planner.type_handle
        session.planner.run(array("q", [handle("input")]), array("q", [1, handle("output"), 4]))
        return session.prepare(0, steps=count, output_type="output", capacity=1, budget=3 * count,
                               confidence=1.0, scratch=bytearray(3))

    current = compile_graph(("input", "feature", "output"))
    candidate = compile_graph(("input", "feature", "refined", "output"))
    inputs = bytes(index % 256 for index in range(count))
    labels = bytes(value ^ (index % 3 == 0) for index, value in enumerate(inputs))
    baseline = bytes((index % 4 != 0) for index in range(count))
    ends = array("q", range(1, count + 1))
    observations, expected_labels = Packed(inputs, ends), Packed(labels, ends)
    expected_old = bytes(value == label for value, label in zip(inputs, labels, strict=True))
    expected_new = bytes((value ^ 1) == label for value, label in zip(inputs, labels, strict=True))
    limit = count // 2

    def tally(old: bytes, new: bytes) -> GraphReplayVerdict:
        retained_losses = sum(prior > after for prior, after in zip(baseline, new, strict=True))
        retained_wins = sum(prior < after for prior, after in zip(baseline, new, strict=True))
        current_losses = sum(prior > after for prior, after in zip(old, new, strict=True))
        current_wins = sum(prior < after for prior, after in zip(old, new, strict=True))
        return GraphReplayVerdict(retained_losses <= limit and current_losses <= limit,
                                  retained_losses, retained_wins, current_losses, current_wins)

    expected = tally(expected_old, expected_new)
    verdict: GraphReplayVerdict | None = None
    old = new = b""
    if native_gate:
        replay = PreparedGraphReplay(current, candidate)

        def run() -> int:
            nonlocal verdict
            verdict = replay.gate(observations, expected_labels, baseline, max_losses=limit)
            return count

        def outcomes() -> tuple[bytes, bytes]:
            previous, proposed = replay.outcomes()
            return bytes(previous), bytes(proposed)
    else:
        def run() -> int:
            nonlocal old, new, verdict
            old, new = (
                bytes(result.value(row) == bytes([label]) for row, label in enumerate(labels))
                for result in (current.run(observations), candidate.run(observations))
            )
            verdict = tally(old, new)
            return count

        def outcomes() -> tuple[bytes, bytes]:
            return old, new

    def check() -> None:
        if verdict != expected or outcomes() != (expected_old, expected_new):
            raise RuntimeError("composed graph replay disagrees with exact per-case outcomes")

    return run, check


def composed() -> tuple[Callable[[], int], Callable[[], None]]:
    return _composed_replay(True)


def composed_reference() -> tuple[Callable[[], int], Callable[[], None]]:
    return _composed_replay(False)


def guarded_graph() -> tuple[Callable[[], int], Callable[[], None]]:
    """Guard one installed graph against a proposal using verified indexed payloads."""
    from nca.planner import Apply, Given
    from nca.retention.graph import GraphReplayBinding, ReplayPayload, exact_bytes
    from nca.retention.native import PayloadSlices
    from nca.retention.routes import GuardedUpdate, ProtectedRoute, RouteCatalog

    count = 256
    directory = tempfile.TemporaryDirectory(prefix="nca-guarded-replay-")
    memory = MemoryStore(Path(directory.name) / "records.bin", capacity_bytes=1 << 20,
                         read_effect="replay.read", write_effect="replay.write")
    effects = frozenset({"replay.read", "replay.write"})
    with effect_scope(effects), expert_scope(effects):
        references = tuple(memory.append(MemoryRecord("case", bytes([row, row]), "control", float(row)))
                           for row in range(count))
    reader = _ReplayExpert("input", "middle")
    writer = _ReplayExpert("middle", "output")
    replacement = _ReplayExpert("middle", "output")
    replacement.manifest = Manifest(writer.manifest.module_id, "2", writer.manifest.contract, effects=frozenset())
    implementation = PortExpert(Path(os.environ["NCA_BENCH_PORTS"]))
    binding = GraphReplayBinding({module.manifest.ref: implementation for module in (reader, writer, replacement)},
                                 capacity=1, scratch_bytes=2, batch_cases=count)
    prefix = Apply(reader, (Given("input", 0),))
    original, proposal = Apply(writer, (prefix,)), Apply(replacement, (prefix,))
    codec = ReplayPayload("input", PayloadSlices(slice(0, 1), slice(1, 2)))
    route = ProtectedRoute("control", ("input",), original, codec, exact_bytes, graph_replay=binding)
    assertion = evaluation("control", benchmark(references), (True,) * count, "lab", records=references)
    catalog = RouteCatalog((route,), (assertion,))
    update: GuardedUpdate | None = None

    def run() -> int:
        nonlocal update
        # Keep the fixture's directory alive while the native memory channel is in use.
        assert directory.name
        with effect_scope(effects), expert_scope(effects):
            update = catalog.replan({"control": proposal}, memory, {"lab"}, max_cases=count, budget=2)
        return count

    def check() -> None:
        if update is None or not update.accepted or update.catalog.routes["control"].plan is not proposal:
            raise RuntimeError("native guarded replay failed to publish the expected version")
        for gate in (update.retained, update.current):
            result = gate.routes[0]
            if result.records != references or result.outcomes != (True,) * count or result.losses or result.wins:
                raise RuntimeError("native guarded replay changed case order or outcomes")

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
