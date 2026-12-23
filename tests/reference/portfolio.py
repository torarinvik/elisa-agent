"""Ranking learners as it was in Python, to compare the native way with."""

from collections.abc import Hashable, Sequence

from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.learning.portfolio import FAILURES, Portfolio


def ranked(chosen: Portfolio, contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> list[str]:
    """The names of the learners that score above nought, the best first, with every score in ``chosen.last``."""
    if len(keys) != len(labels):
        raise ValueError("keys and labels must correspond")
    chosen.last = {}
    fitted = [(key, label) for place, (key, label) in enumerate(zip(keys, labels, strict=True)) if place % 5]
    lesson = [key for key, _ in fitted], [label for _, label in fitted]

    def right(module: Module, key: Hashable, label: Hashable) -> bool:
        try:
            value = invoke_scoped(module, key) if len(contract.inputs) == 1 else invoke_scoped(module, *key)  # type: ignore[misc]
            return bool(chosen.agree(value, label))
        except FAILURES:
            return False
    for name, learner in chosen.learners:
        try:
            module = learner(contract, *lesson)
        except FAILURES:
            continue
        if module is not None:
            chosen.last[name] = sum(right(module, key, label) for key, label in zip(keys[::5], labels[::5], strict=True))
    return sorted((name for name, score in chosen.last.items() if score > 0), key=lambda name: -chosen.last[name])
