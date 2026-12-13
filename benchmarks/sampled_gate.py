"""Exact replay versus sampled admission over growing retained evidence (§43.7).

``cost``: routes gain retained cases every step in a durable store; each step
proposes an update affecting two routes and both gates score it, measuring
cases replayed per decision. ``validity``: many streams of proposals whose
true loss rate just exceeds the tolerance, over an in-memory record table,
measuring how often any is admitted. Losses are synthetic hash draws; this
measures admission, not learning. Run: python benchmarks/sampled_gate.py.
``native`` decides proposals on native routes in Elisa, for ``episode_cpu.py``.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import statistics
import tempfile
from array import array
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any
from time import perf_counter

from nca.abi import Contract, Manifest, Message
from nca.effects import effect_scope, expert_scope
from nca.evidence import benchmark, evaluation
from nca.memory import MemoryRecord, MemoryStore
from nca.objects import Attestation
from nca.planner import Apply, Given
from nca.retention import replay_gate
from nca.retention.routes import ProtectedRoute, RouteCatalog
from nca.retention.native import NativeReplay
from nca.retention.native_sampled import NativeSampledGate
from nca.retention.sampled import SampledGate, decision_level, required_cases
from nca.stats import family_audit_alpha

TOLERANCE, CONFIDENCE, SUCCESS = 0.05, 0.05, 0.8


def fails(proposal: int, reference: str, loss: float) -> bool:
    """Proposal ``proposal`` fails a baseline success with probability loss/SUCCESS."""
    draw = int(hashlib.sha256(f"{proposal}/{reference}".encode()).hexdigest()[:12], 16)
    return draw / 16 ** 12 < loss / SUCCESS


def cost(steps: int, seed: int, routes: int = 8, growth: int = 80) -> dict[str, float | int]:
    rng = random.Random(seed)
    effects = frozenset({"bench.read", "bench.write"})
    exact_cases = sampled_cases = exact_refused = sampled_refused = 0
    exact_seconds = sampled_seconds = 0.0
    last_exact = last_sampled = 0
    with tempfile.TemporaryDirectory(prefix="nca-sampled-") as directory:
        memory = MemoryStore(Path(directory) / "memory.sqlite",
                             capacity_bytes=steps * routes * growth * 512,
                             read_effect="bench.read", write_effect="bench.write")
        try:
            with effect_scope(effects), expert_scope(effects):
                pools: dict[str, list[tuple[str, bool]]] = {f"route-{r}": [] for r in range(routes)}
                gate = SampledGate(memory, (), {"lab"}, tolerance=TOLERANCE,
                                   confidence=CONFIDENCE, seed=seed, max_cases=10 ** 7)
                for step in range(steps):
                    batch: list[Attestation] = []
                    for name, pool in pools.items():
                        new = [(memory.append(MemoryRecord(
                                    "case", json.dumps([name, step, i, rng.random()]).encode(),
                                    "bench@1", float(step))), rng.random() < SUCCESS)
                               for i in range(growth)]
                        pool.extend(new)
                        refs, bits = zip(*new, strict=True)
                        batch.append(evaluation(name, benchmark(refs), bits, "lab", records=refs))
                    gate.add(batch)
                    affected = rng.sample(sorted(pools), 2)
                    loss = rng.choice((0.0, 2 * TOLERANCE))

                    def score(identity: str, record: MemoryRecord) -> bool:
                        nonlocal counted
                        counted += 1
                        return not fails(step, record.ref, loss)

                    counted = 0
                    start = perf_counter()
                    whole = [evaluation(name, benchmark([r for r, _ in pools[name]]),
                                        [b for _, b in pools[name]], "lab",
                                        records=[r for r, _ in pools[name]])
                             for name in affected]
                    exact = replay_gate(memory, whole, {"lab"}, score, max_cases=10 ** 7)
                    exact_seconds += perf_counter() - start
                    exact_cases += counted
                    last_exact = counted
                    exact_refused += not exact.accepted
                    counted = 0
                    start = perf_counter()
                    decision = gate.decide(affected, lambda identity, record, baseline:
                                           baseline and not score(identity, record))
                    sampled_seconds += perf_counter() - start
                    sampled_cases += counted
                    last_sampled = counted
                    sampled_refused += not decision.accepted
        finally:
            memory.close()
    return {"steps": steps, "exact_cases": exact_cases, "sampled_cases": sampled_cases,
            "last_exact": last_exact, "last_sampled": last_sampled,
            "exact_seconds": exact_seconds, "sampled_seconds": sampled_seconds,
            "exact_refused": exact_refused, "sampled_refused": sampled_refused}


@dataclass
class Reader:
    version: str
    faulty: bool = False
    calls: int = 0

    @property
    def manifest(self) -> Manifest:
        return Manifest("reader", self.version, Contract(("input",), "output"),
                        effects=frozenset())

    def invoke(self, value: bytes) -> bytes:
        self.calls += 1
        return b"fault" if self.faulty else value


def decode(record: MemoryRecord) -> tuple[Sequence[Message], bytes]:
    return (Message("input", record.payload, "input"),), record.payload


def same(output: Any, label: Any) -> bool:
    return output == label


def catalog(size: int, seed: int) -> dict[str, int]:
    """Expert invocations for a faulty then a faithful update, by gate."""
    rng = random.Random(seed)
    effects = frozenset({"bench.read", "bench.write"})
    result: dict[str, int] = {"cases": size}
    with tempfile.TemporaryDirectory(prefix="nca-sampled-catalog-") as directory:
        memory = MemoryStore(Path(directory) / "memory.sqlite", capacity_bytes=size * 512,
                             read_effect="bench.read", write_effect="bench.write")
        try:
            with effect_scope(effects), expert_scope(effects):
                refs = [memory.append(MemoryRecord("case", rng.randbytes(16), "bench@1",
                                                   float(i))) for i in range(size)]
                claims = (evaluation("root", benchmark(refs), [True] * size, "lab",
                                     records=refs),)
                for mode in ("exact", "sampled"):
                    old = Reader("1")
                    routes = RouteCatalog((ProtectedRoute(
                        "root", ("input",), Apply(old, (Given("input", 0),)), decode, same),),
                        claims)
                    gate = (SampledGate(memory, claims, {"lab"}, tolerance=TOLERANCE,
                                        confidence=CONFIDENCE, seed=seed, max_cases=size)
                            if mode == "sampled" else None)
                    for label, candidate in (("faulty", Reader("2", faulty=True)),
                                             ("faithful", Reader("3"))):
                        old.calls = 0
                        update = routes.replace(((old, candidate),), memory, {"lab"},
                                                max_cases=size, budget=1, sampler=gate)
                        result[f"{mode}_{label}_invocations"] = old.calls + candidate.calls
                        result[f"{mode}_{label}_accepted"] = int(update.accepted)
        finally:
            memory.close()
    return result


class Table:
    """In-memory records for the validity simulation; the gate only reads."""

    read_effect, write_effect = "bench.read", "bench.write"

    def get(self, reference: str) -> MemoryRecord:
        return MemoryRecord("case", reference.encode(), "bench@1", 0.0)


def validity(streams: int, decisions: int, loss: float, seed: int) -> dict[str, float | int]:
    admitted_streams = admitted = 0
    for stream in range(streams):
        rng = random.Random(seed * 100003 + stream)
        claims = []
        for name in ("a", "b"):
            refs = [f"{stream}/{name}/{i}" for i in range(4000)]
            bits = [rng.random() < SUCCESS for _ in refs]
            claims.append(evaluation(name, benchmark(refs), bits, "lab", records=refs))
        gate = SampledGate(Table(), claims, {"lab"}, tolerance=TOLERANCE,  # type: ignore[arg-type]
                           confidence=CONFIDENCE, seed=stream, max_cases=10 ** 6)
        any_admitted = False
        for k in range(decisions):
            proposal = stream * 1000 + k
            decision = gate.decide(["a", "b"], lambda identity, record, baseline:
                                   baseline and identity == "a"
                                   and fails(proposal, record.ref, loss))
            assert not decision.insufficient
            admitted += decision.accepted
            any_admitted |= decision.accepted
        admitted_streams += any_admitted
    return {"streams": streams, "decisions": decisions, "loss": loss,
            "admitted": admitted, "streams_with_admission": admitted_streams}


def native() -> tuple[Callable[[], int], Callable[[], None]]:
    """Sampled admission in Elisa on sixteen native routes, half judged by a native judge: 1024 decisions a crossing,
    each changing two routes, to the versions their retained baselines record, which lose nothing, or to the others,
    which lose cases, eight decisions at a time. Each batch is a trial from the same state, so it repeats the same
    draws and answers without using up the pools."""
    routes, decisions, tolerance = 16, 1024, 0.25
    pairs = routes // 2
    counts = array("q", (required_cases(tolerance, family_audit_alpha(decision_level(CONFIDENCE, index), 2))
                         for index in range(decisions)))
    per_route = max(sum(counts[pair::pairs]) for pair in range(pairs))
    generator = random.Random(0)
    replay = NativeReplay(capacity=4, max_cases=routes * per_route)
    versions = [replay.library(Path(os.environ[name])) for name in ("NCA_BENCH_EXPERT", "NCA_BENCH_HESITANT")]
    judge = replay.library(Path(os.environ["NCA_BENCH_JUDGE"]))
    gate = NativeSampledGate(replay, tolerance=tolerance, confidence=CONFIDENCE, seed=0)
    for route in range(routes):
        replay.route(versions[route % 2], judge=judge if route % 4 < 2 else None)
        cases = []
        for _ in range(per_route):
            input = bytes(generator.randrange(256) for _ in range(generator.choice((2, 3))))
            # The echoing version answers the first byte; the hesitant one inverts it unless its chance is nought.
            label = input[:1] if route % 2 == 0 else bytes([input[0] ^ 255])
            cases.append(replay.retain(route, input, label, passed=route % 2 == 0 or input[1] > 0))
        gate.add(route, cases)
    proposals = [({route: versions[route % 2] for route in (2 * pair, 2 * pair + 1)},
                  {route: versions[1 - route % 2] for route in (2 * pair, 2 * pair + 1)}) for pair in range(pairs)]
    rows = gate.encode([proposals[index % pairs][index // pairs % 2] for index in range(decisions)])
    indices = array("q", range(decisions))
    accepted = array("q", (1 - index // pairs % 2 for index in range(decisions)))
    verdicts, losses = array("q", bytes(32 * decisions)), array("q", bytes(8 * len(rows)))

    def run() -> int:
        return gate.decide_encoded(rows, verdicts, losses, commit=False)

    def check() -> None:
        if verdicts[0::4] != indices or verdicts[1::4] != counts or verdicts[2::4] != accepted:
            raise RuntimeError("unexpected sampled decisions")

    return run, check


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--steps", type=int, nargs="+", default=[25, 50, 100])
    parser.add_argument("--seeds", type=int, nargs="+", default=[3680, 3681, 3682])
    parser.add_argument("--streams", type=int, default=1000)
    args = parser.parse_args()
    for steps in args.steps:
        runs = [cost(steps, seed) for seed in args.seeds]
        summary = {key: (statistics.mean(float(run[key]) for run in runs),
                         statistics.stdev(float(run[key]) for run in runs))
                   for key in runs[0] if key != "steps"}
        print(json.dumps({"steps": steps, **summary}))
    for size in (1000, 4000, 16000):
        for seed in (3683, 3684, 3685):
            print(json.dumps(catalog(size, seed)))
    for loss in (1.05 * TOLERANCE, 2 * TOLERANCE):
        print(json.dumps(validity(args.streams, 20, loss, args.seeds[0])))


if __name__ == "__main__":
    main()
