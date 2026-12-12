"""Choosing native experts in Elisa, a batch of observations at a time (§83, §84, §87.5).

``NativeChooser`` keeps the experts, keys, records and exploring state of native choosing in arrays that Elisa
reads and updates in one call per batch. Elisa describes each situation with a native describer, ranks the experts
that fit it by their keys, follows routers into further groups, explores within an allowance, and judges what was
explored by each observation's feedback, publishing records and exploring state only when the whole batch succeeds.
"""
from __future__ import annotations

import math
import os
from array import array
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path

from nca import native
from nca.episodes import Expert, Packed, Result, Workspace

SIGNALS = ("given", "seldom", "stale")
"""What a signal of doubt reads: a value given with each expert, how seldom the expert was asked, or how long
ago it was last asked, as ``nca.exploring.allowance.Counts`` reads them when every asking is noted."""


@dataclass(frozen=True)
class ChooserState:
    """What a ``NativeChooser`` has learned: its records, its explorings' allowances and trusts, and how often and
    when each expert was asked, as copies."""

    confirmed: array[int]
    paid: array[float]
    allowances: array[float]
    given_up: array[float]
    trust: array[float]
    taken: array[int]
    last: array[int]
    tally: array[int]
    usual: array[float]


class NativeChooser:
    """Ask native experts in Elisa, the likeliest for its cost first, a batch of observations at a time.

    ``describer`` is a native library whose ``nca_step_v1`` writes the description of a situation as ``width``
    little-endian doubles. Experts belong to numbered groups; each observation starts in group 0. Of a group's
    experts that fit the situation, by its type and, for one that answers, the type asked for, at most ``offered``
    are offered in the order their keys give for their cost (§83.1). A router leads to the experts of another group
    in the situation it writes, of its output type, and they wait among the others at its own chance (§84.2). The
    experts are asked until one confirms with a belief times its confidence of at least ``confidence``, none waits,
    or the next would pass the batch's ``budget`` or the observation's ``step_budget``. An observation's accepted
    output is paid its feedback, unless that is -1, and the expert's record is published once the whole batch has
    succeeded (§83.6). Experts and keys may be added between batches (§86.4).

    A group given an exploring with ``explore`` may ask one expert first out of its turn, as
    ``nca.exploring.Exploring`` would with the named ``signals`` (§87.5); ``lasting`` is how long a look lasts for
    a ``stale`` signal. The count-based signals count every asking.
    """

    def __init__(self, describer: Path, *, width: int, sharpness: float = 14.0, signals: Sequence[str] = (),
                 lasting: float = 50.0) -> None:
        if type(width) is not int or width <= 0:
            raise ValueError("a description needs a positive width")
        if not (math.isfinite(sharpness) and sharpness > 0):
            raise ValueError("the sharpness of keys must be positive")
        if any(signal not in SIGNALS for signal in signals):
            raise ValueError(f"signals are among {SIGNALS}")
        if not (math.isfinite(lasting) and lasting > 0):
            raise ValueError("how long a look lasts is positive")
        module = native.load("episodes")
        if module is None or not hasattr(module, "run_routed"):
            raise RuntimeError("native choosing requires a compiled episodes extension with run_routed")
        self._run = module.run_routed
        self._describer = _library_path(describer) + b"\0"
        self.width, self.sharpness, self.signals = width, sharpness, tuple(signals)
        self._types: dict[str, int] = {}
        self._paths = bytearray()
        self._columns = array("q")
        self._keys, self._owners = array("d"), array("q")
        self._confirmed, self._paid = array("q"), array("d")
        self._missing = array("d")
        self._kinds = array("q", [SIGNALS.index(signal) for signal in signals])
        self._lasting = array("d", [lasting]) * len(signals)
        self._given, self._taken, self._last = array("d"), array("q"), array("q")
        self._parameters, self._allowances, self._given_up, self._trust = (array("d") for _ in range(4))
        self._groups, self._tally, self._usual = array("q"), array("q", [0, 0]), array("d", [0.0])

    def __len__(self) -> int:
        return len(self._confirmed)

    def install(self, expert: Expert, key: Sequence[float] | None = None, *, group: int = 0,
                leads_to: int | None = None, doubts: Sequence[float] = ()) -> int:
        """Add an expert to a group, with a key if one is given, and return its index. A router names the group it
        leads to, and its output type is that of the situations it writes. ``doubts`` gives the expert's value for
        each ``given`` signal, in order."""
        if type(expert.cost) is not int or expert.cost <= 0:
            raise ValueError("a native expert's cost must be a positive integer")
        if type(group) is not int or group < 0 or (leads_to is not None and (type(leads_to) is not int or leads_to < 0)):
            raise ValueError("groups are numbered from nought")
        given = iter(doubts)
        row = array("d", [next(given, math.nan) if signal == "given" else 0.0 for signal in self.signals])
        if next(given, None) is not None or not all(math.isfinite(value) for value in row):
            raise ValueError("an expert needs one finite value for each given signal")
        self._paths += _library_path(expert.library) + b"\0"
        self._columns.extend((len(self._paths), self._type(expert.input_type), self._type(expert.output_type),
                              expert.cost, group, -1 if leads_to is None else leads_to))
        self._confirmed.append(0)
        self._paid.append(0.0)
        self._given.extend(row)
        self._taken.append(0)
        self._last.append(-1)
        if key is not None:
            self.add_key(len(self) - 1, key)
        return len(self) - 1

    def add_key(self, index: int, key: Sequence[float]) -> None:
        """Give an expert one more key; an expert serving unlike situations may have one for each kind."""
        if not 0 <= index < len(self):
            raise IndexError("no expert has this index")
        values = array("d", key)
        if len(values) != self.width or not all(math.isfinite(value) for value in values):
            raise ValueError("a key must have the description's width and finite values")
        self._keys.extend(values)
        self._owners.append(index)

    def explore(self, groups: Iterable[int], *, rate: float, cap: float, start: float = 0.0, trust: float = 1.0,
                floor: float = 0.05, pace: float = 0.02, opportunities: float = 1.0) -> int:
        """Let the groups named explore on one shared allowance, with the terms of ``nca.exploring.Exploring`` and
        a ``Weighing`` of ``opportunities``, and return the exploring's index."""
        if not all(math.isfinite(amount) and amount >= 0.0 for amount in (rate, cap, start, trust, floor, opportunities)):
            raise ValueError("the allowance, the trusts and the opportunities are finite and not negative")
        if not 0.0 < pace <= 1.0:
            raise ValueError("the pace is a share above nought")
        groups = list(groups)
        if any(type(group) is not int or group < 0 for group in groups) or len(set(groups)) != len(groups):
            raise ValueError("groups are distinct and numbered from nought")
        if any(group < len(self._groups) and self._groups[group] >= 0 for group in groups):
            raise ValueError("a group explores with one exploring")
        index = len(self._allowances)
        for group in groups:
            self._groups.extend([-1] * (group + 1 - len(self._groups)))
            self._groups[group] = index
        self._parameters.extend((rate, cap, floor, pace, opportunities))
        self._allowances.append(min(start, cap))
        self._given_up.append(0.0)
        self._trust.extend([max(trust, floor)] * len(self.signals))
        return index

    def allowance(self, exploring: int) -> float:
        """What an exploring may still give up."""
        return self._allowances[exploring]

    def given_up(self, exploring: int) -> float:
        """The sum of the gaps an exploring has paid."""
        return self._given_up[exploring]

    def trust(self, exploring: int) -> tuple[float, ...]:
        """How far an exploring trusts each signal, in the unit of worth."""
        width = len(self.signals)
        return tuple(self._trust[exploring * width:(exploring + 1) * width])

    def evidence(self, index: int) -> tuple[int, float]:
        """How often an expert's output was paid for, and the sum of what it was paid."""
        return self._confirmed[index], self._paid[index]

    def belief(self, index: int) -> float:
        """How far an expert that confirms is believed: one until it has failed."""
        return (self._paid[index] + 1.0) / (self._confirmed[index] + 1.0)

    def asked(self, index: int) -> int:
        """How often an expert has been asked."""
        return self._taken[index]

    def snapshot(self) -> ChooserState:
        """A copy of what the chooser has learned."""
        return ChooserState(*(array(state.typecode, state) for state in self._learned()))

    def restore(self, state: ChooserState) -> None:
        """Return to what a snapshot of this chooser held, with the same experts and explorings."""
        saved = (state.confirmed, state.paid, state.allowances, state.given_up, state.trust, state.taken,
                 state.last, state.tally, state.usual)
        if any(len(kept) != len(held) or kept.typecode != held.typecode
               for kept, held in zip(saved, self._learned(), strict=True)):
            raise ValueError("the state was not taken from a chooser with these experts and explorings")
        for kept, held in zip(saved, self._learned(), strict=True):
            held[:] = kept

    def _learned(self) -> tuple[array, ...]:
        return (self._confirmed, self._paid, self._allowances, self._given_up, self._trust, self._taken,
                self._last, self._tally, self._usual)

    def run(self, observations: Packed, *, input_type: str, output_type: str, budget: int, confidence: float,
            workspace: Workspace, feedback: Sequence[float] | None = None, step_budget: int | None = None,
            offered: int | None = None, situation_capacity: int | None = None) -> Result:
        """Choose and ask experts for each observation; the workspace's capacity bounds each output, and
        ``situation_capacity``, by default the same, each situation a router writes."""
        count = len(observations.ends)
        capacity = len(workspace._storage) // max(len(workspace._lengths), 1)
        if len(workspace._lengths) != count or capacity <= 0:
            raise ValueError("workspace does not fit this batch")
        if feedback is None:
            if len(self._missing) != count:
                self._missing = array("d", [-1.0]) * count
            feedback = self._missing
        routing = dict(input_type=self._types.get(input_type, -1), output_type=self._types.get(output_type, -1),
                       budget=budget, step_budget=-1 if step_budget is None else step_budget,
                       confidence=confidence, capacity=capacity,
                       situation_capacity=capacity if situation_capacity is None else situation_capacity,
                       sharpness=self.sharpness, width=self.width, offered=-1 if offered is None else offered)
        exploration = dict(parameters=self._parameters, allowances=self._allowances, given_up=self._given_up,
                           trust=self._trust, groups=self._groups, kinds=self._kinds, lasting=self._lasting,
                           given=self._given, taken=self._taken, last=self._last, tally=self._tally,
                           usual=self._usual)
        outcome = self._run(self._paths, self._columns, self._describer, self._keys, self._owners,
                            self._confirmed, self._paid, routing, exploration, observations.data, observations.ends,
                            feedback, workspace._storage, workspace._lengths, workspace._choices)
        return Result(**outcome, choices=workspace._choices, lengths=workspace._lengths, capacity=capacity,
                      storage=workspace._storage)

    def _type(self, name: str) -> int:
        if not name:
            raise ValueError("a native expert needs input and output types")
        return self._types.setdefault(name, len(self._types))


def _library_path(library: Path) -> bytes:
    path = os.fsencode(Path(library).resolve())
    if b"\0" in path:
        raise ValueError("native library paths must not contain NUL")
    return path
