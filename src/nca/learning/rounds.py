"""Share one budget among resumable attempts in doubling rounds (THEORY §49.2–49.3).

Each round doubles the amount every unfinished attempt may have spent in total, so
cheap attempts finish before costly ones receive more, and no cap has to be chosen:
the rounds stop where the budget stops (``NCA.capped_work_monotone``,
``NCA.uniform_cap_minimax``, ``NCA.doubling_rounds``). An attempt must resume at no
cost, reporting its total spending so far. One that stops below its allowance has
failed for a reason more budget cannot fix, and is dropped. ``first_of`` joins
several attempts at one goal into one attempt that shares its allowance among them.
"""

from collections.abc import Callable, Sequence
from typing import Any, TypeVar

from nca import native

Result = TypeVar("Result")
Attempt = Callable[[int], tuple[Result | None, int]]
"""Given a limit on total spending, the result if reached and the total spent so far."""

_MOST = 1 << 62
"""The largest budget that the kernel counts; a larger one is as good as this."""


def _ask(kernel: Any, shared: Any, attempts: Sequence[Attempt[Result]], position: int) -> Result | None:
    """Let the attempt at a position go on to the kernel's limit, and keep what it reports."""
    limit = kernel.attempt_limit(shared)
    result, used = attempts[position](limit)
    if not 0 <= used <= limit:
        used = -1
    try:
        kernel.report_attempt(shared, used, result is not None)
    except kernel.AttemptError:
        raise ValueError("an attempt must report spending between its last report and its limit") from None
    return result


def doubling_rounds(attempts: Sequence[Attempt[Result]], budget: int) -> tuple[list[Result | None], int]:
    """Results in the order of the attempts, and the budget spent."""
    if type(budget) is not int or budget < 0:
        raise ValueError("the budget must be a nonnegative integer")
    kernel = native.load("searches")
    if kernel is None:
        from nca.learning.references import rounds as reference
        return reference.doubling_rounds(attempts, budget)
    results: list[Result | None] = [None] * len(attempts)
    shared = kernel.share_budget(len(attempts), min(budget, _MOST), True)
    while (position := kernel.next_attempt(shared)) >= 0:
        results[position] = _ask(kernel, shared, attempts, position)
    return results, kernel.attempts_spent(shared)


def first_of(attempts: Sequence[Attempt[Result]]) -> Attempt[Result]:
    """One attempt from several at the same goal, returning the first result found.

    Each allowance is divided equally among the attempts still running; one that
    stops below its share is finished, and what it left passes to the others.
    """
    kernel = native.load("searches")
    if kernel is None:
        from nca.learning.references import rounds as reference
        return reference.first_of(attempts)
    shared = kernel.share_budget(len(attempts), 0, False)

    def attempt(allowed: int) -> tuple[Result | None, int]:
        kernel.allow_attempts(shared, min(allowed, _MOST))
        result = None
        while result is None and (position := kernel.next_attempt(shared)) >= 0:
            result = _ask(kernel, shared, attempts, position)
        return result, kernel.attempts_spent(shared)
    return attempt
