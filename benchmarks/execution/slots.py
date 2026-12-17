"""A sustained slotted route (THEORY §20.27).

``choosing`` runs ``choose`` from ``tests/native/slots.elisa`` on 4,096 one-byte
observations, with the ports test expert's flip filling both of its slots: an even byte is
flipped twice and an odd one once, every flip a slot call back into the kernel. Run with
``benchmarks/episode_cpu.py execution.slots:choosing --kernel episodes --entry
run_slotted_graph``, ``NCA_BENCH_PORT_EXPERT`` naming the built ports expert and
``NCA_BENCH_SLOT_EXPERT`` the built slots expert.

``planned`` plans 64 requests over a library with a generic slotted chooser, has Elisa compile
their plans into programs and runs every program on its 256 observations in one call, every
batch anew. Run it with ``--kernel planning --entry scoped_shallow --entry scoped_slotted
--with episodes:run_slotted_programs:1`` and the same two experts.
"""

from __future__ import annotations

import os
from array import array
from collections.abc import Callable
from pathlib import Path

from nca import native
from nca.abi import Calls, Contract, Manifest
from nca.episodes import Packed, PortExpert, Result, Workspace
from nca.planner import Apply, Given
from nca.planner.scoped_batch import ScopedRequests, scoped_shallow
from nca.runtime.slots import SlotBatch, SlotCalls, SlotObservations, SlotPrograms, SlotRoute, SlotWorkspace

STEPS = 4096
PLANNED_REQUESTS = ((("a",), "box[a]"), (("b",), "box[b]"), (("a",), "c"), (("b", "a"), "box[a]"))
PLANNED_BATCH = 64
PLANNED_STEPS = 256


class _Declaration:
    def __init__(self, name: str, contract: Contract) -> None:
        self.manifest = Manifest(f"bench.{name}", "1", contract, calls=tuple(Calls(2., 1.) for _ in contract.slots))

    def invoke(self, *inputs: object) -> object:
        raise AssertionError("slotted execution must use the native expert")


def choosing() -> tuple[Callable[[], int], Callable[[], None]]:
    flip = _Declaration("flip", Contract(("x",), "x"))
    choose = _Declaration("choose", Contract(("x",), "x", ((("x",), "x"), (("x",), "x"))))
    implementations = {flip.manifest.ref: PortExpert(Path(os.environ["NCA_BENCH_PORT_EXPERT"])),
                       choose.manifest.ref: PortExpert(Path(os.environ["NCA_BENCH_SLOT_EXPERT"]), abi=3)}
    filling = Apply(flip, (Given("x"),))
    route = SlotRoute(Apply(choose, (Given("x"),), (filling, filling)), implementations, ("x",))
    observations = Packed(bytes(step % 256 for step in range(STEPS)), array("q", range(1, STEPS + 1)))
    workspace = Workspace(STEPS, 4)
    results: list[Result] = []

    def run() -> int:
        results[:] = [route.run(observations, steps=STEPS, capacity=4, budget=1 << 40, confidence=0.,
                                workspace=workspace)]
        return STEPS

    def check() -> None:
        result = results[0]
        if result.accepted != STEPS or result.attempts != STEPS + STEPS // 2 * 3:
            raise RuntimeError("unexpected counters from the slotted route")
        if any(result.value(step) != bytes([step % 256 ^ (step % 2)]) for step in range(STEPS)):
            raise RuntimeError("unexpected answers from the slotted route")

    return run, check


def planned() -> tuple[Callable[[], int], Callable[[], None]]:
    kernel = native.load("planning")
    if kernel is None:
        raise RuntimeError("the native planning kernel is not available")
    steps = (_Declaration("ab", Contract(("a",), "b")), _Declaration("bc", Contract(("b",), "c")))
    chooser = _Declaration("pick", Contract(("?x",), "box[?x]", ((("?x",), "c"), (("?x",), "c"))))
    flip = PortExpert(Path(os.environ["NCA_BENCH_PORT_EXPERT"]))
    implementations = {steps[0].manifest.ref: flip, steps[1].manifest.ref: flip,
                       chooser.manifest.ref: PortExpert(Path(os.environ["NCA_BENCH_SLOT_EXPERT"]), abi=3)}
    modules = [chooser, *steps]
    requests = [PLANNED_REQUESTS[item % len(PLANNED_REQUESTS)] for item in range(PLANNED_BATCH)]
    # One observation of each request's givens a step, packed once for each count of givens.
    packs = {count: Packed(bytes(step * count % 256 for step in range(PLANNED_STEPS * count)),
                           array("q", range(1, PLANNED_STEPS * count + 1)))
             for count in {len(available) for available, _ in PLANNED_REQUESTS}}
    # The requests, calls and observations are prepared once; each batch plans, compiles and runs.
    packed_requests = ScopedRequests(modules, requests)
    calls = SlotCalls(modules, implementations)
    observations = SlotObservations([packs[len(available)] for available, _ in requests])
    workspace = SlotWorkspace(PLANNED_BATCH, PLANNED_STEPS, 4)
    latest: list[SlotBatch] = []

    def run() -> int:
        plans = scoped_shallow(kernel, modules, packed_requests, fuel=4, specialization_fuel=4)
        latest[:] = [SlotPrograms(plans, calls).run_all(observations, steps=PLANNED_STEPS, capacity=4,
                                                        budget=1 << 40, confidence=0., workspace=workspace)]
        return PLANNED_BATCH * PLANNED_STEPS

    def check() -> None:
        plans = scoped_shallow(kernel, modules, requests, fuel=4, specialization_fuel=4)
        for index, (available, _) in enumerate(requests):
            plan = plans[index]
            if plan is None:
                raise RuntimeError("a planned request has no plan")
            expected = SlotRoute(plan, implementations, available).run(
                packs[len(available)], steps=PLANNED_STEPS, capacity=4, budget=1 << 40, confidence=0.)
            result = latest[0][index]
            if result is None:
                raise RuntimeError("a planned request did not run")
            if (result.spent, result.attempts, result.accepted) != (expected.spent, expected.attempts,
                                                                    expected.accepted):
                raise RuntimeError("unexpected counters from a compiled program")
            if any(result.value(step) != expected.value(step) for step in range(PLANNED_STEPS)):
                raise RuntimeError("unexpected answers from a compiled program")

    return run, check
