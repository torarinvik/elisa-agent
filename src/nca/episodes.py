"""Batch API for trusted native experts. Each episode starts with empty working memory."""

from __future__ import annotations

import os
from array import array
from dataclasses import dataclass
from pathlib import Path
from typing import Sequence

from nca import native


@dataclass(frozen=True, slots=True)
class Expert:
    """A trusted shared library implementing nca_step_v1, with a positive integer cost."""

    library: Path
    input_type: str
    output_type: str
    cost: int = 1


@dataclass(frozen=True, slots=True)
class Result:
    """Packed outputs. A choice of -1 means no invocation, a length of zero no acceptance."""

    spent: int
    attempts: int
    accepted: int
    choices: array[int]
    lengths: array[int]
    capacity: int
    storage: bytearray

    def value(self, index: int) -> memoryview | None:
        """Borrow the accepted bytes at a step, without copying."""
        length = self.lengths[index]
        if not length:
            return None
        offset = (index % len(self.lengths)) * self.capacity
        return memoryview(self.storage)[offset:offset + length].toreadonly()


class Session:
    """Preserve native evidence buffers between independent episodes in registration order."""

    def __init__(self, experts: Sequence[Expert]) -> None:
        module = native.load("episodes")
        if module is None:
            raise RuntimeError("Native episodes require an enabled, compiled episodes extension")
        self._run = module.run
        self._experts = tuple(
            dict(library=os.fspath(item.library.resolve()), input_type=item.input_type,
                 output_type=item.output_type, cost=item.cost)
            for item in experts
        )
        self._confirmed = array("q", [0]) * len(experts)
        self._paid = array("d", [0.0]) * len(experts)

    def evidence(self, index: int) -> tuple[int, float]:
        """Read the number of observed rewards and their sum for one expert."""
        return self._confirmed[index], self._paid[index]

    def run(self, observations: Sequence[bytes], *, input_type: str, output_type: str,
            capacity: int, budget: int, confidence: float, feedback: Sequence[float]) -> Result:
        """Run one batch. Use -1 for missing feedback and [0, 1] for observed rewards."""
        if capacity <= 0:
            raise ValueError("capacity must be positive")
        count = len(observations)
        storage = bytearray(count * capacity)
        lengths = array("q", [0]) * count
        choices = array("q", [0]) * count
        options = dict(input_type=input_type, output_type=output_type, capacity=capacity,
                       budget=budget, confidence=confidence)
        outcome = self._run(self._experts, self._confirmed, self._paid, options,
                            observations, feedback, storage, lengths, choices)
        return Result(**outcome, choices=choices, lengths=lengths, capacity=capacity, storage=storage)
