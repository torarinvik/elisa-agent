"""Which argument answers for which of the positions that a plan must use, for the searches written in Python."""

from __future__ import annotations

import itertools
from functools import lru_cache


@lru_cache(maxsize=1024)
def assignments(required: frozenset[int], count: int) -> tuple[tuple[frozenset[int], ...], ...]:
    """Distribute required positions, most evenly first and lexically within ties."""
    ordered = sorted(required)
    choices = sorted(itertools.product(range(count), repeat=len(ordered)),
                     key=lambda choice: (max((choice.count(j) for j in range(count)), default=0), choice))
    return tuple(tuple(frozenset(position for position, argument in zip(ordered, choice) if argument == j)
                       for j in range(count)) for choice in choices)
