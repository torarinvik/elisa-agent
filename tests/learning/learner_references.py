"""The learners of the theory as plain Python, which the native ones are compared with."""

from collections.abc import Callable, Hashable, Sequence
from random import Random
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


class _Exhausted(Exception):
    """A query or state limit was reached, or the answers contradict each other."""


def reference_learned(query: Callable[[tuple[Hashable, ...]], Any], alphabet: Sequence[Hashable], sample: Sequence[tuple[tuple[Hashable, ...], Any]], *,
                  rng: Random, max_length: int, max_queries: int, max_states: int, checks: int = 100,
                  answers: dict[tuple[Hashable, ...], Any] | None = None) -> Machine | None:
    """The machine ``nca.learning.state_machine.learn_machine`` learns, asking the same in the same order (§51)."""
    if not alphabet or any(type(limit) is not int or limit < 1 for limit in (max_queries, max_states)):
        raise ValueError("an alphabet and positive limits are required")
    known = answers if answers is not None else {}

    def ask(word: tuple[Hashable, ...]) -> Any:
        if word not in known:
            if len(known) >= max_queries:
                raise _Exhausted
            known[word] = query(word)
        return known[word]

    suffixes: list[tuple[Hashable, ...]] = [()]
    prefixes: list[tuple[Hashable, ...]] = [()]
    first_limit = len({label for _, label in sample}) + 1

    def row(word: tuple[Hashable, ...]) -> tuple[Any, ...]:
        return tuple(ask(word + suffix) for suffix in suffixes)

    try:
        while True:
            limit = min(max_states, first_limit) if len(suffixes) == 1 else max_states
            index = {row(prefix): position for position, prefix in enumerate(prefixes)}
            pending = list(prefixes)
            while pending:
                prefix = pending.pop()
                for symbol in alphabet:
                    extended = (*prefix, symbol)
                    if row(extended) not in index:
                        if len(prefixes) >= limit:
                            raise _Exhausted
                        index[row(extended)] = len(prefixes)
                        prefixes.append(extended)
                        pending.append(extended)
            machine = Machine({(position, symbol): index[row((*prefix, symbol))]
                               for position, prefix in enumerate(prefixes) for symbol in alphabet},
                              tuple(ask(prefix) for prefix in prefixes))
            known_symbols = set(alphabet)
            wrong = next((word for word, label in sample
                          if known_symbols.issuperset(word) and machine.run(word) != label), None)
            if wrong is None:
                for _ in range(checks):
                    word = tuple(rng.choice(alphabet) for _ in range(rng.randint(0, max_length)))
                    if machine.run(word) != ask(word):
                        wrong = word
                        break
            if wrong is None:
                return machine
            previous = ask(wrong)
            for cut in range(1, len(wrong) + 1):
                answer = ask(prefixes[machine.state(wrong[:cut])] + wrong[cut:])
                if answer != previous:
                    if wrong[cut:] in suffixes:
                        raise _Exhausted
                    suffixes.append(wrong[cut:])
                    break
                previous = answer
            else:
                raise _Exhausted
    except _Exhausted:
        return None
