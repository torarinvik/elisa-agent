"""The causal structures over some variables as they were enumerated in Python, to compare the native ones with."""

from collections.abc import Sequence
from itertools import combinations, product

from nca.evidence.causes import Variable, _acyclic


def structures(variables: Sequence[Variable], most_parents: int,
               max_graphs: int = (1 << 63) - 1) -> list[dict[Variable, tuple[Variable, ...]]]:
    choices = [[parents for size in range(min(most_parents, len(variables) - 1) + 1)
                for parents in combinations([other for other in variables if other != variable], size)]
               for variable in variables]
    found: list[dict[Variable, tuple[Variable, ...]]] = []
    for choice in product(*choices):
        structure = dict(zip(variables, choice, strict=True))
        if _acyclic(structure):
            if len(found) == max_graphs:
                raise ValueError("causal graph enumeration exceeds its resource budget")
            found.append(structure)
    return found
