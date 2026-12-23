"""The Python reference of native budget sharing among attempts (``nca.learning.rounds``)."""

from collections.abc import Sequence

from nca.learning.rounds import Attempt, Result


def doubling_rounds(attempts: Sequence[Attempt[Result]], budget: int) -> tuple[list[Result | None], int]:
    """``nca.learning.rounds.doubling_rounds`` on a checked budget."""
    results: list[Result | None] = [None] * len(attempts)
    spent = [0] * len(attempts)
    active = list(range(len(attempts)))
    cap = 1
    while active and sum(spent) < budget:
        for position in list(active):
            allowed = min(cap, spent[position] + budget - sum(spent))
            if allowed <= spent[position]:
                continue
            result, used = attempts[position](allowed)
            if not spent[position] <= used <= allowed:
                raise ValueError("an attempt must report spending between its last report and its limit")
            if result is not None or used < allowed:
                active.remove(position)
            results[position], spent[position] = result, used
        cap *= 2
    return results, sum(spent)


def first_of(attempts: Sequence[Attempt[Result]]) -> Attempt[Result]:
    """``nca.learning.rounds.first_of``."""
    spent = [0] * len(attempts)
    running = list(range(len(attempts)))

    def attempt(allowed: int) -> tuple[Result | None, int]:
        while running and sum(spent) < allowed:
            order = list(running)
            for index, position in enumerate(order):
                share = -(-(allowed - sum(spent)) // (len(order) - index))
                if share <= 0:
                    continue
                limit = spent[position] + share
                result, used = attempts[position](limit)
                if not spent[position] <= used <= limit:
                    raise ValueError("an attempt must report spending between its last report and its limit")
                spent[position] = used
                if result is not None:
                    return result, sum(spent)
                if used < limit:
                    running.remove(position)
        return None, sum(spent)
    return attempt
