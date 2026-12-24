"""Experts calibrated by groups of their inputs (THEORY §37).

``Grouped`` reads each input through the rung fitted on labeled inputs of
that input's group, as computed by a grouping function of the input. An
input whose group has no rung is read uncalibrated and reports no risk,
which leaves a risk ledger uncertified (§33.2).
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Mapping, Sequence
from typing import Any

import numpy as np

from nca.abi import Module
from nca.effects import effect_call, invoke_scoped
from nca.ladder import Calibrated, Rung, _ask
from nca.ladder.rungs import all_weights


class Grouped:
    def __init__(self, module: Module, group: Callable[[Any], Hashable],
                 rungs: Mapping[Hashable, Rung]) -> None:
        self.module = module
        self.manifest = module.manifest
        self.group = group
        self.readers = {key: Calibrated(rung) for key, rung in rungs.items()}

    def invoke(self, value: Any) -> tuple[float, ...]:
        reader = self.readers.get(self.group(value))
        return tuple(invoke_scoped(self.module, value)) if reader is None else invoke_scoped(reader, value)

    def risk(self, output: Sequence[float], *inputs: Any) -> float | None:
        reader = self.readers.get(self.group(inputs[0]))
        return None if reader is None else effect_call(reader.manifest.effects, reader.risk, output)


def fit_groups(module: Module, group: Callable[[Any], Hashable], values: Sequence[Any],
               labels: Sequence[int]) -> dict[Hashable, Rung]:
    """One rung per group present among the labeled ``values``, each fitted on
    that group's values (§37.2). The expert may tell more classes apart in one
    group than in another. It is asked about all values, in their order,
    before anything is fitted."""
    if len(values) != len(labels):
        raise ValueError("fitting needs one label per value")
    if not len(values):
        return {}
    numbers: dict[Hashable, int] = {}
    groups = array("q", (numbers.setdefault(group(value), len(numbers)) for value in values))
    weights = all_weights(module, values)
    kept = _ask("fit_groups", np.concatenate(weights), array("q", map(len, weights)), array("q", labels), groups,
                len(numbers))
    return {key: Rung._keeping(module, _ask("group_rung", kept, number)) for key, number in numbers.items()}
