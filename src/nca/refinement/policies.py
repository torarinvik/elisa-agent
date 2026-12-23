"""Scheduling, stopping and certification policies for budgeted refinement.

The nca.ladder API re-exports these policies. Their implementation depends on
refinement state and declared costs, independently of numerical reader backends.
"""
from __future__ import annotations

import math
from array import array
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from itertools import accumulate, chain
from operator import attrgetter
from typing import TYPE_CHECKING, Any

from nca import native

if TYPE_CHECKING:
    from nca.ladder import Rung


@dataclass(frozen=True)
class State:
    """Refinement after a step: the bound, the summed charges of items that
    can still climb, and the cost spent so far."""

    bound: float
    open_charge: float
    cost: float


_NUMBERS = attrgetter("bound", "open_charge", "cost")
"""What the kernels take of a state."""


Stop = Callable[[State], bool]
"""A stopping rule: abstain now, given the state of refinement."""


ClimbPriority = Callable[[int, float, float], float]
"""Priority of an open item given its index, current charge and next cost."""


def charge_per_cost(index: int, charge: float, cost: float) -> float:
    """Rank a current charge by the declared cost of its next invocation.

    This is a heuristic, not a guarantee that the charge will fall. A free
    invocation takes priority. ``refine`` resolves rounded-score ties by
    comparing the exact binary64 ratios, then preserves item order on equality.
    """
    if not math.isfinite(cost) or cost < 0:
        raise ValueError("next invocation cost must be finite and nonnegative")
    return math.inf if cost == 0 else charge / cost


def _ratio_greater(a: float, b: float, c: float, d: float) -> bool:
    """Compare a/b > c/d exactly for finite nonnegative a,c and positive b,d."""
    return bool(native.required("policies").ratio_above(a, b, c, d))


def _cost_aware_choice(open_: Sequence[int], charges: dict[int, float],
                       ladders: Sequence[Sequence[Rung]], levels: Sequence[int]) -> int:
    """First maximum ratio; only rounded ties need exact integer arithmetic."""
    kernel = native.required("policies")
    costs = array("d", [ladders[item][levels[item] + 1].cost for item in open_])
    try:
        return open_[kernel.choose_item(array("d", map(charges.__getitem__, open_)), costs)]
    except kernel.PolicyError:
        raise ValueError("charges must not be negative, and next invocation costs finite and nonnegative") from None


def stopping_rule(runs: Sequence[tuple[Sequence[State], bool, float]], delta: float,
                  lam: float, width: float = 0.25, *, open_charge: bool = False) -> Stop:
    """A predictive stopping rule (§22.4), fitted on refinement runs of held-out
    inputs, each its trace, whether it answered, and its final cost.

    States are binned by ``log10(bound / delta)`` (unbounded states share a
    bin). The rule abstains in a bin where the fraction of states that went on
    to answer is below ``lam`` times their mean remaining cost: refinement
    there buys less than ``lam`` coverage per unit of compute. Unseen bins
    continue. At a zero target, all unfinished states share the unbounded
    bound bin.
    When ``open_charge`` is set, split finite-bound bins by the fraction of
    the bound charged to open items. With an unbounded account, use the open
    charge relative to the target instead. A zero bound has its own bin.
    """
    if math.isnan(delta) or delta < 0:
        raise ValueError("target must be nonnegative and not NaN")
    if not math.isfinite(width) or width <= 0:
        raise ValueError("bin width must be positive and finite")
    if not math.isfinite(lam) or lam < 0:
        raise ValueError("cost weight must be nonnegative and finite")

    kernel = native.required("policies")
    traces, answered, costs = zip(*runs, strict=True) if runs else ((), (), ())
    states = array("d", chain.from_iterable(map(_NUMBERS, chain.from_iterable(traces))))
    rule = kernel.fit_stopping(states, array("q", accumulate(map(len, traces))), array("d", answered), array("d", costs),
                               delta, lam, width, open_charge)

    def stop(state: State) -> bool:
        return bool(kernel.stops(rule, state.bound, state.open_charge, state.cost))

    return stop


def certification_possible(budget: int, delta: float, alpha: float) -> bool:
    """Whether a zero-error, full-coverage checking sample could pass (§17.6)."""
    from nca.stats import clopper_pearson_within

    if budget < 0 or not 0 < delta < 1 or not 0 < alpha < 1:
        raise ValueError("requires a nonnegative budget and delta, alpha strictly between 0 and 1")
    return clopper_pearson_within(0, budget, alpha, delta)


INFLATIONS = (4.0, 2.0, 1.5, 1.25, 1.0, 0.75, 0.5)
"""Candidate policies for ``certify``: refinement targets ``δ / λ`` for these
inflation factors ``λ``; below 1 a policy answers above its bound."""


def certify(candidates: Sequence[tuple[int, int]], delta: float, alpha: float,
            order: Sequence[int] | None = None) -> list[int]:
    """Fixed-sequence risk control (``NCA.fixed_sequence_le``).

    ``candidates[i]`` gives the number of audit inputs policy ``i`` answered
    and how many of those it got wrong. Policies are tested in ``order``
    (default: as listed), which must be fixed without looking at these
    audit inputs, for example from a separate audit part. Each is declared
    safe when the Clopper–Pearson upper bound on its error rate among
    answered inputs is at most ``delta``; testing stops at the first policy
    not declared safe. Returns the policies declared safe. With probability
    at least ``1 - alpha`` over the audit, *every* returned policy's error
    rate among answered inputs is at most ``delta``, so any of them may be
    deployed, such as the one answering most.
    """
    tested = array("q", range(len(candidates)) if order is None else order)
    return list(tested[:_audited("declare_safe", candidates, tested, _below(alpha), _below(delta))])


def certification_order(candidates: Sequence[tuple[int, int]], alpha: float) -> list[int]:
    """Policies ordered from most to least likely to be certified, judged on a
    separate audit part: by Clopper–Pearson upper bound, then by inputs
    answered."""
    return list(_audited("order_audits", candidates, _below(alpha)))


def _below(level: float) -> float:
    """The number of the kernels at or next below a level."""
    number = float(level)
    return math.nextafter(number, -math.inf) if number > level else number


def _audited(function: str, candidates: Sequence[tuple[int, int]], *arguments: Any) -> Any:
    """What a kernel's function says of audits."""
    kernel = native.required("policies")
    try:
        return getattr(kernel, function)(array("q", chain.from_iterable(candidates)), *arguments)
    except kernel.PolicyError:
        raise ValueError("requires integer counts 0 <= wrong <= answered, and alpha strictly between zero and one") from None
