"""Choosing native experts in Elisa, a batch of observations at a time (§83, §84, §87.5).

``NativeChooser`` holds a ``RoutedChooser`` of ``native/public/routed_choosing.elisa``, which an Elisa program uses by
itself: the experts, their keys and records and the exploring state. Elisa describes each situation with a native
describer, ranks the experts that fit it by their keys, follows routers into further groups, explores within an
allowance, and judges what was explored by each observation's feedback, publishing what it learned only when the whole
batch succeeds.
"""
from __future__ import annotations

import uuid
from array import array
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, NoReturn

from nca import native, objects
from nca.episodes import Expert, HostedExpert, Packed, Result, Step, Workspace

SIGNALS = ("given", "seldom", "stale")
"""What a signal of doubt reads: a value given with each expert, how seldom the expert was asked, or how long
ago it was last asked, as ``nca.exploring.allowance.Counts`` reads them when every asking is noted."""


_REFUSALS = {"Setting": "the width, the sharpness of keys and how long a look lasts are positive",
             "Expert": "a native expert needs input and output types, a positive cost and groups numbered from nought",
             "Key": "a key must have the description's width and finite values",
             "Doubts": "an expert needs one finite value for each given signal",
             "Allowance": "the allowance, the trusts and the opportunities are finite and not negative",
             "Pace": "the pace is a share above nought",
             "Group": "groups are distinct and numbered from nought",
             "Exploring": "a group explores with one exploring",
             "OtherConfiguration": "the state was not taken from a chooser with this routing configuration",
             "Damaged": "the state is damaged"}


def _refused(error: Any) -> NoReturn:
    if error.variant == "Unknown":
        raise IndexError("no expert or exploring has this index") from error
    raise ValueError(_REFUSALS[error.variant]) from error


_EARLIER = ("this chooser state was saved in an earlier form that is no longer read; "
            "take a new snapshot of the chooser and save that")


def __getattr__(name: str) -> NoReturn:
    # States pickled in the earlier form name this class before their own.
    if name == "_RoutingIdentity":
        raise ValueError(_EARLIER)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


@dataclass(frozen=True, eq=False, init=False)
class ChooserState:
    """What a ``NativeChooser`` has learned: its records, its explorings' allowances and trusts, and how often and
    when each expert was asked, with the digest of the configuration that gave them their meaning."""

    image: bytes
    """The state as ``ChooserStates::saved`` writes it."""

    def __init__(self, image: bytes, *earlier: object) -> None:
        if earlier or not isinstance(image, bytes):
            raise ValueError(_EARLIER)
        object.__setattr__(self, "image", image)

    def __reduce__(self) -> tuple[type[ChooserState], tuple[bytes]]:
        return ChooserState, (self.image,)

    def __setstate__(self, state: object) -> NoReturn:
        raise ValueError(_EARLIER)

    def __eq__(self, other: object) -> bool:
        """Whether both learned the same values, though experts of another kind may have taught them."""
        return bool(native.required("episodes").alike_states(self.image, other.image)
                    if isinstance(other, ChooserState) else NotImplemented)

    __hash__ = None  # type: ignore[assignment]


class _Steps:
    """The steps of the experts that Python answers for, by number."""

    def __init__(self) -> None:
        self.steps: dict[int, Step] = {}

    def __call__(self, index: int, message: bytes, previous: bytes, output: bytearray, confidence: bytearray) -> int:
        length = self.steps[index](memoryview(message), memoryview(previous), memoryview(output),
                                   memoryview(confidence).cast("d"))
        if type(length) is not int:
            raise TypeError(f"a hosted step returns the length of its answer, not {type(length).__name__}")
        return length


class _Fixed:
    """A setting that a chooser keeps, since what it learned has its meaning only with it."""

    def __set_name__(self, owner: type, name: str) -> None:
        self.name = name

    def __get__(self, chooser: object, owner: type | None = None) -> Any:
        return self if chooser is None else chooser.__dict__[self.name]

    def __set__(self, chooser: object, value: object) -> NoReturn:
        raise AttributeError(f"a chooser's {self.name} cannot be changed; make a new chooser with the other {self.name}")


class NativeChooser:
    """Ask native experts in Elisa, the likeliest for its cost first, a batch of observations at a time.

    ``describer`` is a native library whose ``nca_step_v1`` writes the description of a situation as ``width``
    finite little-endian doubles. Its confidence must be in [0, 1] even though it does not influence ranking.
    Experts belong to numbered groups; each observation starts in group 0. Of a group's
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

    An installed ``HostedExpert`` is chosen, asked and charged in Elisa as a library is, and Elisa calls its Python
    step when it asks it (§93.5).
    """

    width, sharpness, signals = _Fixed(), _Fixed(), _Fixed()

    def __init__(self, describer: Path, *, width: int, sharpness: float = 14.0, signals: Sequence[str] = (),
                 lasting: float = 50.0) -> None:
        if type(width) is not int or width <= 0:
            raise ValueError("a description needs a positive width")
        if any(signal not in SIGNALS for signal in signals):
            raise ValueError(f"signals are among {SIGNALS}")
        self._kernel = native.required("episodes")
        self.__dict__.update(width=width, sharpness=sharpness, signals=tuple(signals))
        self._steps = _Steps()
        # A registered path denotes one immutable artifact for this chooser, so its file is read once.
        self._digests: dict[bytes, bytes] = {}
        path = native.library_path(describer)
        try:
            self._kept = self._kernel.open_chooser(path, self._digest(path, describer),
                                                   dict(width=width, sharpness=sharpness, lasting=lasting),
                                                   array("q", map(SIGNALS.index, signals)))
        except self._kernel.ChooserError as error:
            _refused(error)

    def _digest(self, path: bytes, library: Path) -> bytes:
        if path not in self._digests:
            self._digests[path] = objects.file_digest(library).encode()
        return self._digests[path]

    def __len__(self) -> int:
        return int(self._kernel.chooser_size(self._kept))

    def install(self, expert: Expert | HostedExpert, key: Sequence[float] | None = None, *, group: int = 0,
                leads_to: int | None = None, doubts: Sequence[float] = ()) -> int:
        """Add an expert to a group, with a key if one is given, and return its index. A router names the group it
        leads to, and its output type is that of the situations it writes. ``doubts`` gives the expert's value for
        each ``given`` signal, in order."""
        if isinstance(expert, HostedExpert) and not callable(expert.step):
            raise TypeError("a hosted expert's step must be callable")
        if type(expert.cost) is not int or type(group) is not int or (leads_to is not None and (type(leads_to) is not int
                                                                                                or leads_to < 0)):
            raise ValueError(_REFUSALS["Expert"])
        if max(expert.cost, group, leads_to or 0) >= 2**63:
            raise OverflowError("expert costs and groups must fit signed 64-bit columns")
        if not isinstance(expert.input_type, str) or not isinstance(expert.output_type, str):
            raise ValueError(_REFUSALS["Expert"])
        values = array("d", () if key is None else key)
        if key is not None and not values:
            raise ValueError(_REFUSALS["Key"])
        if isinstance(expert, HostedExpert):
            # What a function does has no digest, so a state fits only the chooser that it was taken from.
            path, named = b"", uuid.uuid4().bytes
        else:
            path = native.library_path(expert.library)
            named = self._digest(path, expert.library)
        try:
            index = int(self._kernel.install_expert(self._kept, dict(
                path=path, named=named, input_type=expert.input_type.encode(), output_type=expert.output_type.encode(),
                cost=expert.cost, group=group, leads_to=-1 if leads_to is None else leads_to), values, array("d", doubts)))
        except self._kernel.ChooserError as error:
            _refused(error)
        if isinstance(expert, HostedExpert):
            self._steps.steps[index] = expert.step
        return index

    def add_key(self, index: int, key: Sequence[float]) -> None:
        """Give an expert one more key; an expert serving unlike situations may have one for each kind."""
        try:
            self._kernel.add_expert_key(self._kept, index, array("d", key))
        except self._kernel.ChooserError as error:
            _refused(error)

    def explore(self, groups: Iterable[int], *, rate: float, cap: float, start: float = 0.0, trust: float = 1.0,
                floor: float = 0.05, pace: float = 0.02, opportunities: float = 1.0) -> int:
        """Let the groups named explore on one shared allowance, with the terms of ``nca.exploring.Exploring`` and
        a ``Weighing`` of ``opportunities``, and return the exploring's index."""
        try:
            return int(self._kernel.explore_groups(self._kept, array("q", groups), dict(
                rate=rate, cap=cap, start=start, trust=trust, floor=floor, pace=pace, opportunities=opportunities)))
        except self._kernel.ChooserError as error:
            _refused(error)

    def _exploring(self, exploring: int) -> Any:
        try:
            return self._kernel.exploring_record(self._kept, exploring)
        except self._kernel.ChooserError as error:
            _refused(error)

    def _expert(self, index: int) -> Any:
        try:
            return self._kernel.expert_record(self._kept, index)
        except self._kernel.ChooserError as error:
            _refused(error)

    def allowance(self, exploring: int) -> float:
        """What an exploring may still give up."""
        return float(self._exploring(exploring)["allowance"])

    def given_up(self, exploring: int) -> float:
        """The sum of the gaps an exploring has paid."""
        return float(self._exploring(exploring)["given_up"])

    def trust(self, exploring: int) -> tuple[float, ...]:
        """How far an exploring trusts each signal, in the unit of worth."""
        return tuple(self._exploring(exploring)["trust"])

    def evidence(self, index: int) -> tuple[int, float]:
        """How often an expert's output was paid for, and the sum of what it was paid."""
        record = self._expert(index)
        return int(record["confirmed"]), float(record["paid"])

    def belief(self, index: int) -> float:
        """How far an expert that confirms is believed: one until it has failed."""
        return float(self._expert(index)["belief"])

    def asked(self, index: int) -> int:
        """How often an expert has been asked."""
        return int(self._expert(index)["asked"])

    def snapshot(self) -> ChooserState:
        """What the chooser has learned."""
        return ChooserState(bytes(self._kernel.chooser_state(self._kept)))

    def restore(self, state: ChooserState) -> None:
        """Return to what a snapshot of this chooser held, with the same experts and explorings."""
        try:
            self._kernel.restore_chooser(self._kept, state.image)
        except self._kernel.ChooserError as error:
            _refused(error)

    def run(self, observations: Packed, *, input_type: str, output_type: str, budget: int, confidence: float,
            workspace: Workspace, feedback: Sequence[float] | None = None, step_budget: int | None = None,
            offered: int | None = None, situation_capacity: int | None = None) -> Result:
        """Choose and ask experts for each observation; the workspace's capacity bounds each output, and
        ``situation_capacity``, by default the same, each situation a router writes."""
        count = len(observations.ends)
        capacity = len(workspace._storage) // max(len(workspace._lengths), 1)
        if len(workspace._lengths) != count or capacity <= 0:
            raise ValueError("workspace does not fit this batch")
        outcome = self._kernel.choose_experts(
            self._kept, dict(input_type=input_type.encode(), output_type=output_type.encode(), budget=budget,
                             step_budget=-1 if step_budget is None else step_budget, confidence=confidence,
                             capacity=capacity, offered=-1 if offered is None else offered,
                             situation_capacity=capacity if situation_capacity is None else situation_capacity),
            observations.data, observations.ends, array("d") if feedback is None else feedback, workspace._storage,
            workspace._lengths, workspace._choices, self._steps)
        return Result(outcome["spent"], outcome["attempts"], outcome["accepted"], workspace._choices,
                      workspace._lengths, capacity, workspace._storage)
