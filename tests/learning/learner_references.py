"""The learners of the theory as plain Python, which the native ones are compared with."""

from collections.abc import Hashable, Sequence
from typing import Any

from nca.learning.state_machine import Machine


def reference_composed(paid: Sequence[tuple[tuple[Hashable, ...], Any]], refused: Sequence[tuple[tuple[Hashable, ...], Any]] = (), *,
             budget: int = 20000) -> Machine | None:
    """The machine ``nca.learning.state_machine.composed`` finds, by trying the moves in turn (§62)."""
    answers = list(dict.fromkeys(answer for _, answer in paid))
    state = {answer: index + 1 for index, answer in enumerate(answers)}
    cases = sorted(((tuple(word), state[answer]) for word, answer in paid), key=lambda case: len(case[0]))
    barred = [(tuple(word), state[answer]) for word, answer in refused if answer in state]
    table: dict[tuple[int, Hashable], int] = {}
    left = [budget]

    def open_move() -> tuple[tuple[int, Hashable], list[int]] | bool:
        for word, answer in cases:
            current = 0
            for place, symbol in enumerate(word):
                if (current, symbol) not in table:
                    last = place == len(word) - 1
                    return (current, symbol), [answer] if last else sorted(state.values(), key=lambda s: s != current)
                current = table[current, symbol]
            if current != answer:
                return False
        for word, answer in barred:
            current = 0
            for symbol in word:
                current = table.get((current, symbol), -1)
                if current < 0:
                    break
            if current == answer:
                return False
        return True

    def fits() -> bool:
        left[0] -= 1
        if left[0] < 0:
            return False
        met = open_move()
        if isinstance(met, bool):
            return met
        key, moves = met
        for move in moves:
            table[key] = move
            if fits():
                return True
            del table[key]
        return False

    return Machine(dict(table), (None, *answers)) if fits() else None
