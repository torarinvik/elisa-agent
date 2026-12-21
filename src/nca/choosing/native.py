"""Choosing native experts in Elisa, a batch of observations at a time (§83, §84, §87.5).

``NativeChooser`` keeps the experts, keys, records and exploring state of native choosing in arrays that Elisa
reads and updates in one call per batch. Elisa describes each situation with a native describer, ranks the experts
that fit it by their keys, follows routers into further groups, explores within an allowance, and judges what was
explored by each observation's feedback, publishing records and exploring state only when the whole batch succeeds.
"""
from __future__ import annotations

import hashlib
import math
import uuid
from array import array
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from pathlib import Path

from nca import native, objects
from nca.episodes import Expert, HostedExpert, Packed, Result, Step, Workspace

SIGNALS = ("given", "seldom", "stale")
"""What a signal of doubt reads: a value given with each expert, how seldom the expert was asked, or how long
ago it was last asked, as ``nca.exploring.allowance.Counts`` reads them when every asking is noted."""


@dataclass(frozen=True)
class _RoutingIdentity:
    width: int
    sharpness: float
    signals: tuple[str, ...]
    types: tuple[str, ...]
    columns: tuple[bytes, ...]
    hosted_owner: uuid.UUID | None
    libraries: tuple[objects.Ref, ...] = ()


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
    # Equality compares learned values, including across different backends.
    # Restore additionally requires the configuration that gave the slots meaning.
    identity: _RoutingIdentity | None = field(default=None, repr=False, compare=False)
    layout: tuple[tuple[str, int], ...] = field(init=False, repr=False, compare=False)
    """The typecode and length of each array, in the order of the fields. A state lends out each of its arrays
    for as long as it lives, so none of them can be resized and the layout stays true."""
    _lent: tuple[memoryview, ...] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        object.__setattr__(self, "layout", _layout(self.arrays()))
        object.__setattr__(self, "_lent", tuple(map(memoryview, self.arrays())))

    def __reduce__(self) -> tuple[type[ChooserState], tuple[object, ...]]:
        return ChooserState, (*self.arrays(), self.identity)

    def arrays(self) -> tuple[array, ...]:
        """The learned arrays, in the order of the fields."""
        return (self.confirmed, self.paid, self.allowances, self.given_up, self.trust, self.taken, self.last,
                self.tally, self.usual)


def _layout(arrays: Iterable[array]) -> tuple[tuple[str, int], ...]:
    return tuple((kept.typecode, len(kept)) for kept in arrays)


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
        self._run, self._run_hosted = module.run_routed, module.run_routed_hosted
        # The steps of the hosted experts, by index, and what one raised in the latest run.
        self._steps: dict[int, Step] = {}
        self._raised: BaseException | None = None
        self._describer = native.library_path(describer)
        # A registered path denotes one immutable artifact for this chooser.
        self._libraries = {self._describer: objects.file_digest(describer)}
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
        self._learned = (self._confirmed, self._paid, self._allowances, self._given_up, self._trust, self._taken,
                         self._last, self._tally, self._usual)
        # The layout of the learned arrays, kept until an expert or an exploring grows them.
        self._identity: _RoutingIdentity | None = None
        self._hosted_owner: uuid.UUID | None = None
        self._shape: tuple[tuple[str, int], ...] | None = None
        # The routing record of the latest run, reused while its terms stay the same.
        self._routing: tuple[tuple[object, ...], dict[str, int | float]] | None = None
        # The arrays only grow in place, so one record names them for every run.
        self._exploration = dict(parameters=self._parameters, allowances=self._allowances, given_up=self._given_up,
                                 trust=self._trust, groups=self._groups, kinds=self._kinds, lasting=self._lasting,
                                 given=self._given, taken=self._taken, last=self._last, tally=self._tally,
                                 usual=self._usual)

    def __len__(self) -> int:
        return len(self._confirmed)

    def install(self, expert: Expert | HostedExpert, key: Sequence[float] | None = None, *, group: int = 0,
                leads_to: int | None = None, doubts: Sequence[float] = ()) -> int:
        """Add an expert to a group, with a key if one is given, and return its index. A router names the group it
        leads to, and its output type is that of the situations it writes. ``doubts`` gives the expert's value for
        each ``given`` signal, in order."""
        if isinstance(expert, HostedExpert) and not callable(expert.step):
            raise TypeError("a hosted expert's step must be callable")
        if type(expert.cost) is not int or expert.cost <= 0:
            raise ValueError("a native expert's cost must be a positive integer")
        if type(group) is not int or group < 0 or (leads_to is not None and (type(leads_to) is not int or leads_to < 0)):
            raise ValueError("groups are numbered from nought")
        if max(expert.cost, group, leads_to or 0) >= 2**63:
            raise OverflowError("expert costs and groups must fit signed 64-bit columns")
        if not all(isinstance(name, str) and name for name in (expert.input_type, expert.output_type)):
            raise ValueError("a native expert needs input and output types")
        values = self._validated_key(key) if key is not None else None
        given = iter(doubts)
        row = array("d", [next(given, math.nan) if signal == "given" else 0.0 for signal in self.signals])
        if any(True for _ in given) or not all(math.isfinite(value) for value in row):
            raise ValueError("an expert needs one finite value for each given signal")
        # An expert the host steps has an empty path.
        if isinstance(expert, HostedExpert):
            if self._hosted_owner is None:
                self._hosted_owner = uuid.uuid4()
            self._steps[len(self)] = expert.step
            path = b"\0"
        else:
            path = native.library_path(expert.library)
            if path not in self._libraries:
                self._libraries[path] = objects.file_digest(expert.library)
        self._paths += path
        self._columns.extend((len(self._paths), self._type(expert.input_type), self._type(expert.output_type),
                              expert.cost, group, -1 if leads_to is None else leads_to))
        self._confirmed.append(0)
        self._paid.append(0.0)
        self._given.extend(row)
        self._taken.append(0)
        self._last.append(-1)
        # A new expert may bring a type the cached routing record did not know.
        self._shape, self._routing, self._identity = None, None, None
        if values is not None:
            self._keys.extend(values)
            self._owners.append(len(self) - 1)
        return len(self) - 1

    def add_key(self, index: int, key: Sequence[float]) -> None:
        """Give an expert one more key; an expert serving unlike situations may have one for each kind."""
        if not 0 <= index < len(self):
            raise IndexError("no expert has this index")
        self._keys.extend(self._validated_key(key))
        self._owners.append(index)
        self._identity = None

    def _validated_key(self, key: Sequence[float]) -> array[float]:
        values = array("d", key)
        if len(values) != self.width or not all(math.isfinite(value) for value in values):
            raise ValueError("a key must have the description's width and finite values")
        return values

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
        self._shape, self._identity = None, None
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

    def _routing_identity(self) -> _RoutingIdentity:
        # Hash each packed column separately without copying the key matrix.
        # Only registration changes these columns. Repeated restores reuse the result.
        identity = self._identity
        if (identity is None or identity.width != self.width or identity.sharpness != self.sharpness
                or identity.signals != self.signals):
            columns = (self._describer, self._paths, self._columns, self._keys, self._owners,
                       self._parameters, self._groups, self._given, self._kinds, self._lasting)
            identity = _RoutingIdentity(self.width, self.sharpness, self.signals, tuple(self._types),
                                        tuple(hashlib.sha256(column).digest() for column in columns),
                                        self._hosted_owner, tuple(self._libraries.values()))
            self._identity = identity
        return identity

    def snapshot(self) -> ChooserState:
        """A copy of what the chooser has learned."""
        return ChooserState(self._confirmed[:], self._paid[:], self._allowances[:], self._given_up[:],
                            self._trust[:], self._taken[:], self._last[:], self._tally[:], self._usual[:],
                            self._routing_identity())

    def restore(self, state: ChooserState) -> None:
        """Return to what a snapshot of this chooser held, with the same experts and explorings."""
        if self._shape is None:
            self._shape = _layout(self._learned)
        identity = self._routing_identity()
        if state.layout != self._shape or (state.identity is not identity and state.identity != identity):
            raise ValueError("the state was not taken from a chooser with this routing configuration")
        confirmed, paid, allowances, given_up, trust, taken, last, tally, usual = self._learned
        confirmed[:], paid[:], allowances[:], given_up[:], trust[:] = (state.confirmed, state.paid, state.allowances,
                                                                       state.given_up, state.trust)
        taken[:], last[:], tally[:], usual[:] = state.taken, state.last, state.tally, state.usual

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
        terms = (input_type, output_type, budget, step_budget, confidence, capacity, situation_capacity,
                 self.sharpness, self.width, offered)
        if self._routing is None or self._routing[0] != terms:
            self._routing = terms, dict(
                input_type=self._types.get(input_type, -1), output_type=self._types.get(output_type, -1),
                budget=budget, step_budget=-1 if step_budget is None else step_budget, confidence=confidence,
                capacity=capacity, situation_capacity=capacity if situation_capacity is None else situation_capacity,
                sharpness=self.sharpness, width=self.width, offered=-1 if offered is None else offered)
        arguments = (self._paths, self._columns, self._describer, self._keys, self._owners, self._confirmed,
                     self._paid, self._routing[1], self._exploration, observations.data, observations.ends, feedback,
                     workspace._storage, workspace._lengths, workspace._choices)
        if not self._steps:
            outcome = self._run(*arguments)
        else:
            self._raised = None
            try:
                outcome = self._run_hosted(*arguments, self._host)
            except Exception as failure:
                if self._raised is None:
                    raise
                raise self._raised from failure
            finally:
                self._raised = None
        return Result(outcome["spent"], outcome["attempts"], outcome["accepted"], workspace._choices,
                      workspace._lengths, capacity, workspace._storage)

    def _host(self, index: int, input: memoryview, previous: memoryview, output: memoryview,
              confidence: memoryview) -> int:
        # A step that raises or answers with no length fails as a library's does, with a negative length, so
        # Elisa publishes nothing of the batch; the run raises what it raised.
        try:
            length = self._steps[index](input, previous, output, confidence)
            if type(length) is not int:
                raise TypeError(f"a hosted step returns the length of its answer, not {type(length).__name__}")
        except BaseException as error:
            self._raised = error
            return -1
        return length

    def _type(self, name: str) -> int:
        return self._types.setdefault(name, len(self._types))
