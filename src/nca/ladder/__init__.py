"""Calibrated ladders of interchangeable experts and budgeted refinement.

Generic over experts: a *ladder* for a contract is every installed module with
that contract whose output is a probability distribution, ordered by declared
cost. Each rung carries temperatures fitted on held-out labeled inputs, one for its
full output and one per restricted decision it serves (fitted on the held-out
inputs whose label is among the decision's classes), so its risk estimates
the error probability of the decision actually made. ``SecondLook`` wraps any such
expert into a costlier one with the same contract that averages its readings
of several views of the input; it joins ladders like any other expert.

``refine`` reads every item at the bottom of its ladder and, while the sum of
risks (the union bound) exceeds the target ``δ``, moves the riskiest item one
rung up, using its latest reading. An item's risk is measured against the
decision it serves: among the classes ``C`` it ranges over, possibly grouped,
the decision picks the group holding the most probable class, with risk
``1 - p(group) / p(C)``. This never exceeds ``1 - max p`` when the most
probable class is in ``C`` (``NCA.restricted_risk_le``,
``NCA.grouped_risk_le``). What each item is charged may depend on the
readings: a consumer's *certificate* returns a risk account, each item's
charge, summing to a bound on the answer's error probability (for example
the risks of the decisions it serves, ``NCA.certificate_error_le``); by
default every item is charged the risk of a fixed decision. It abstains when
no rung remains. For
calibrated risks the error among answered inputs is at most ``δ``
(``NCA.selective_risk_le``). For known independent reductions,
``NCA.threshold_optimal`` characterizes a different objective: bound plus
priced compute. The current largest-charge rule need not minimize compute;
with a floor ``ρ`` per item, ``n`` items need ``n · ρ ≤ δ``
(``NCA.length_limit``).

``refine`` may also abstain early (§22). A *floor* is a lower bound on every
bound refinement can still reach, computed from the readings of *fixed*
items, those at the top of their ladder. Once it exceeds ``δ`` refinement
would end in abstention anyway, so abstaining at once changes no answer. A
consumer declares its floor next to its certificate; for the default
account, a sum of charges where fixed items' charges never change, the sum
over fixed items is a floor (``additive_floor``). A *stopping rule* may
abstain earlier still, from the state of refinement; it trades coverage for
compute and never affects the answers given.

``Calibrated`` installs a rung as an expert that outputs its calibrated
distribution and reports the risk of deciding by it, so any route can
charge it per input (§33).

A rung's temperatures are evidence about its expert, not part of it:
``calibration`` states them as an attestation about the expert's reference,
and ``attested`` reads one back into a rung (§28.4).
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from functools import lru_cache
from numbers import Integral
from typing import Any

from nca.abi import Contract, Module
from nca.buffers import doubles, flat, given, room
from nca.native import required
from nca.refinement.policies import (
    INFLATIONS as INFLATIONS,
    ClimbPriority as ClimbPriority,
    State as State,
    Stop as Stop,
    _cost_aware_choice as _cost_aware_choice,
    _ratio_greater as _ratio_greater,
    certification_order as certification_order,
    certification_possible as certification_possible,
    certify as certify,
    charge_per_cost as charge_per_cost,
    stopping_rule as stopping_rule,
)


class MissingCalibrationError(ValueError):
    """A decision lacks the held-out labels needed to fit its temperature."""


Decision = Sequence[int | Sequence[int]] | None
"""What a decision chooses among: ``None`` for all classes; otherwise entries,
each a class or a group of classes. The decision picks the entry holding the
most probable of the classes listed."""

DecisionKey = tuple[int | tuple[int, ...], ...] | None


@lru_cache(maxsize=128)
def _immutable_decision_key(identity: int, decision: tuple) -> DecisionKey:
    """Cache only tuples composed exclusively of immutable built-in integers."""
    if all(type(entry) is int or
           (type(entry) is tuple and all(type(c) is int for c in entry))
           for entry in decision):
        return decision
    return None


def decision_key(decision: Decision) -> DecisionKey:
    if decision is None:
        return None
    if type(decision) is tuple:
        try:
            key = _immutable_decision_key(id(decision), decision)
            if key is not None:
                return key
        except TypeError:
            pass  # A tuple may contain mutable, unhashable groups.

    def index(value: object) -> int:
        if isinstance(value, bool) or not isinstance(value, Integral):
            raise ValueError("decision groups must form a nonempty partition of nonnegative class indices")
        return int(value)

    try:
        return tuple(index(e) if isinstance(e, Integral) else tuple(index(c) for c in e)
                     for e in decision)
    except TypeError as exc:
        raise ValueError("decision groups must form a nonempty partition of nonnegative class indices") from exc


def _fixed_decision(decision: Decision) -> bool:
    """Whether a decision cannot change while refinement is running."""
    if decision is None or type(decision) is range:
        return True
    if type(decision) is not tuple:
        return False
    try:
        return _immutable_decision_key(id(decision), decision) is decision
    except TypeError:
        return False


@lru_cache(maxsize=128)
def _packed(key: DecisionKey) -> tuple[array[int], array[int]]:
    """A decision's classes, and how many each entry has. A class by itself is an entry of one."""
    entries = () if key is None else key
    return (array("q", (c for entry in entries for c in ((entry,) if isinstance(entry, int) else entry))),
            array("q", (1 if isinstance(entry, int) else len(entry) for entry in entries)) or
            array("q", [0] * (key is not None)))


_NO_MASS = "calibrated decision requires finite log weights with positive mass"
_REFUSALS: dict[str, tuple[type[Exception], str]] = {
    "Shape": (ValueError, "the numbers do not belong together"),
    "Partition": (ValueError, "decision groups must form a nonempty partition of nonnegative class indices"),
    "Column": (IndexError, "decision column outside the score matrix"),
    "Temperature": (ValueError, "a decision requires a positive finite temperature"),
    "Mass": (ValueError, _NO_MASS),
    "Weight": (ValueError, "weights that decide must be finite and nonnegative, with positive mass"),
    "Output": (ValueError, "expert output must contain finite nonnegative weights with positive mass"),
    "Label": (ValueError, "calibration labels must be valid class indices"),
    "Unmatched": (MissingCalibrationError, "cannot fit decision temperature without matching held-out labels"),
}


_kernel = lru_cache(maxsize=None)(required)


def _ask(name: str, *arguments: Any) -> Any:
    """Call a function of the kernel ``decoding``, whose refusals are errors of Python's."""
    kernel = _kernel("decoding")
    try:
        return getattr(kernel, name)(*arguments)
    except (kernel.RungError, kernel.EvidenceError) as error:
        kind, text = _REFUSALS[error.variant]
        raise kind(text) from error


def _real(values: Any, name: str) -> memoryview:
    """Real numbers as they are given. What keeps track of gradients is refused, since a reading does not carry them on."""
    if getattr(values, "requires_grad", False):
        raise ValueError(f"{name} must not keep track of gradients: give them detached, and take slopes from `Rung.slopes`")
    try:
        return given(values)
    except (TypeError, OverflowError) as error:
        raise ValueError(f"{name} must be real numeric values, finite and nonnegative") from error


def _floating(values: memoryview) -> bool:
    return (values.format or "B")[-1] in "fd"


def _by_decision(kernel: str, values: memoryview, key: DecisionKey) -> memoryview:
    """Numbers in binary64 for a decision, by what the kernel makes of whole ones, which may lie closer than binary64 tells."""
    if _floating(values):
        return flat(doubles(values))
    output = room("d", values.nbytes // 8)
    _ask(kernel, flat(values).cast("B").cast("q"), values.shape[-1], (values.format or "B")[-1] in "LQ", *_packed(key), output)
    return output


def _logs(log: memoryview, key: DecisionKey) -> memoryview:
    """Log weights as binary64 numbers. Whole ones keep their differences among the decision's classes."""
    return _by_decision("whole_logs", log, key)


def _choosers(weights: memoryview, key: DecisionKey) -> memoryview:
    """Binary64 weights that choose as these do."""
    return _by_decision("whole_marks", weights, key)


def logarithms(chances: Any) -> memoryview:
    """The natural logarithm of each chance, minus infinity for none."""
    numbers = flat(doubles(chances))
    output = room("d", len(numbers))
    _kernel("decoding").logarithms(numbers, output)
    return output


@dataclass(frozen=True)
class RankedObservation:
    """An observation's log weights and the original binary64 ordering data.

    Callers must treat the logits as read-only. The weights
    are an immutable snapshot and retain distinctions lost by logarithms.
    """

    logits: memoryview
    weights: tuple[float, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "logits", _real(self.logits, "log weights"))

    def top(self, classes: Sequence[int] | None = None) -> int:
        """Return the first highest-weight class among the supplied indices."""
        return _ranked_top(self.weights, classes)


def _ranked_top(weights: Sequence[float], classes: Sequence[int] | None) -> int:
    if classes is not None and any(isinstance(i, bool) or not isinstance(i, Integral) or not 0 <= i < len(weights)
                                   for i in classes):
        raise ValueError("classes must contain valid class indices")
    # The weights of other classes need not be numbers that binary64 can hold.
    top = _kernel("decoding").ranked_argmax_checked(
        doubles(weights if classes is None else [weights[i] for i in classes]))
    if top < 0:
        raise ValueError("classes must contain valid class indices" if top == -1 else
                         "ranked weights must be finite and nonnegative")
    return int(top if classes is None else classes[top])


@dataclass(frozen=True)
class RankedReading(Sequence[float]):
    """Calibrated probabilities with the expert's original class ordering."""

    probabilities: tuple[float, ...]
    weights: tuple[float, ...]

    def __len__(self) -> int:
        return len(self.probabilities)

    def __getitem__(self, index: int | slice) -> float | tuple[float, ...]:
        return self.probabilities[index]

    def top(self, classes: Sequence[int] | None = None) -> int:
        return _ranked_top(self.weights, classes)

    def tolist(self) -> list[float]:
        return list(self.probabilities)


def ladder(modules: Sequence[Module], contract: Contract) -> list[Rung]:
    """Rungs for every module with ``contract``, cheapest first."""
    found = [m for m in modules if m.manifest.contract == contract]
    order = required("judging").greatest_first(array("d", (-m.manifest.cost for m in found)))
    return [Rung(found[place]) for place in order]


def risk(reading: Any, classes: Decision = None) -> float:
    """Error probability of the decision over ``classes`` (all if ``None``):
    the share outside the entry holding the most probable class listed."""
    weights = _real(reading, "decision weights")
    if weights.ndim != 1 or not len(weights):
        raise ValueError("decision weights must be a nonempty vector")
    key = decision_key(classes)
    found: float = _ask("weights_risk", flat(doubles(weights)), _choosers(weights, key), *_packed(key))
    return found


@dataclass(frozen=True)
class Distribution:
    """Calibrated probabilities with optional per-item revision identities.

    A revision identifies the observation and calibration within its source.
    Adapters may share a source token when they preserve that identity.
    Consumers without revision support may call this like any other function.
    ``log_lookup`` may preserve mass lost in numerical probabilities; without
    it, ``log`` operates on the returned probabilities and cannot recover it.
    """

    lookup: Callable[[int, Decision], memoryview]
    revision: Callable[[int], int] | None
    source: object = field(default_factory=object, compare=False, repr=False)
    log_lookup: Callable[[int, Decision], memoryview] | None = None

    def __call__(self, i: int, decision: Decision) -> memoryview:
        return self.lookup(i, decision)

    def log(self, i: int, decision: Decision) -> memoryview:
        if self.log_lookup is not None:
            return self.log_lookup(i, decision)
        return logarithms(self.lookup(i, decision))


Reading = memoryview | RankedReading


Certificate = Callable[[Sequence[Reading], Callable[[int, Decision], float],
                        Callable[[int, Decision], memoryview]], dict[int, float] | None]
"""``certificate(readings, risk, distribution)``: a risk account for the
current readings, each charged item's finite nonnegative charge, computed with
``risk(i, decision)`` and the calibrated entry probabilities
``distribution(i, decision)``; the charges sum to a bound on the answer's
error probability. Keys identify refined items. ``None`` if the readings
determine no answer."""


Floor = Callable[[Sequence[Reading], Callable[[int, Decision], float], frozenset[int]],
                 float]
"""``floor(readings, risk, fixed)``: a lower bound on every bound refinement
can reach while the readings of the items in ``fixed`` stay as they are."""


CALIBRATION = "calibration"


from nca.ladder.rungs import (
    Rung as Rung,
    SecondLook as SecondLook,
)

from nca.ladder.engine import (
    Refinement as Refinement,
    refine as refine,
)

from nca.ladder.budgets import (
    _upper_sum as _upper_sum,
    _lower_values as _lower_values,
    _lower_sum as _lower_sum,
    allocate_risk as allocate_risk,
)

from nca.ladder.attestations import (
    recalibrated as recalibrated,
    Calibrated as Calibrated,
    calibration as calibration,
    attested as attested,
)
