"""A sustained slotted route (THEORY §20.27).

``choosing`` runs ``choose`` from ``tests/native/slots.elisa`` on 4,096 one-byte
observations, with the ports test expert's flip filling both of its slots: an even byte is
flipped twice and an odd one once, every flip a slot call back into the kernel. Run with
``benchmarks/episode_cpu.py execution.slots:choosing --kernel episodes --entry
run_slotted_graph``, ``NCA_BENCH_PORT_EXPERT`` naming the built ports expert and
``NCA_BENCH_SLOT_EXPERT`` the built slots expert.
"""

from __future__ import annotations

import os
from array import array
from collections.abc import Callable
from pathlib import Path

from nca.abi import Contract, Manifest
from nca.episodes import Packed, PortExpert, Result, Workspace
from nca.planner import Apply, Given
from nca.runtime.slots import SlotRoute

STEPS = 4096


class _Declaration:
    def __init__(self, name: str, contract: Contract) -> None:
        self.manifest = Manifest(f"bench.{name}", "1", contract)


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
