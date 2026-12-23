"""``nca.learning.state_machine`` as it was in Python, to compare the native learning with."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import dataclass, field
from random import Random
from typing import Any

from nca.abi import Contract, Module
from nca.learning.state_machine import (NO_DIFFERENCE, UNBOUNDED, Delegate, Exhausted, Helper, Machine, MachineExpert,
                                        SummingExpert, Word)


def state(machine: Machine, word: Sequence[Hashable]) -> int:
    """``nca.learning.state_machine.Machine.state`` in Python."""
    current = 0
    for symbol in word:
        current = machine.transitions[current, symbol]
    return current


def composed(paid: Sequence[tuple[Word, Any]], refused: Sequence[tuple[Word, Any]] = (), *,
             budget: int = 20000) -> Machine | None:
    """``nca.learning.state_machine.composed`` in Python."""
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


def learn_machine(query: Callable[[Word], Any], alphabet: Sequence[Hashable], sample: Sequence[tuple[Word, Any]], *,
                  rng: Random, max_length: int, max_queries: int, max_states: int, checks: int = 100,
                  answers: dict[Word, Any] | None = None) -> Machine | None:
    """``nca.learning.state_machine.learn_machine`` in Python."""
    if not alphabet or any(type(limit) is not int or limit < 1 for limit in (max_queries, max_states)):
        raise ValueError("an alphabet and positive limits are required")
    known = answers if answers is not None else {}

    def ask(word: Word) -> Any:
        if word not in known:
            if len(known) >= max_queries:
                raise Exhausted
            known[word] = query(word)
        return known[word]

    suffixes: list[Word] = [()]
    prefixes: list[Word] = [()]
    first_limit = len({label for _, label in sample}) + 1

    def row(word: Word) -> tuple[Any, ...]:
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
                            raise Exhausted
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
                        raise Exhausted
                    suffixes.append(wrong[cut:])
                    break
                previous = answer
            else:
                raise Exhausted
    except Exhausted:
        return None


def stepwise(machine: Machine, undefined: Any, helpers: Sequence[Helper], values: Sequence[Hashable]) -> tuple[Any, ...]:
    """``nca.learning.state_machine.StepwiseExpert.invoke`` in Python."""
    state, answers = 0, []
    for position, symbol in enumerate(values):
        state = machine.transitions.get((state, symbol), -1)
        if state < 0:
            raise ValueError("the sequence leaves what the machine saw")
        answer = machine.outputs[state]
        if undefined is not None and answer == undefined:
            raise ValueError("the machine has no answer for this sequence")
        if isinstance(answer, Delegate):
            answer = helpers[answer.helper](tuple(values[:position + 1]))
        answers.append(answer)
    return tuple(answers)


def summed(machine: Machine, add: Callable[[Any, Any], Any], undefined: Any, values: Sequence[Hashable]) -> Any:
    """``nca.learning.state_machine.SummingExpert.invoke`` in Python."""
    state, total = 0, machine.outputs[0]
    if total == undefined:
        raise ValueError("the machine has no answer for this sequence")
    for symbol in values:
        state = machine.transitions.get((state, symbol), -1)
        if state < 0:
            raise ValueError("the sequence has a symbol the machine never saw")
        step = machine.outputs[state]
        if step == undefined:
            raise ValueError("the machine has no answer for this sequence")
        total = add(total, step)
    return total


def learn_changes(change: Callable[[Word], Any], alphabet: Sequence[Hashable], sample: Sequence[tuple[Word, Any]],
                  add: Callable[[Any, Any], Any], mark: Any, seed: str, max_states: int) -> Machine | None:
    """``nca.learning.state_machine.learn_changes`` in Python."""
    def right(machine: Machine, word: Word, label: Any) -> bool:
        try:
            return bool(summed(machine, add, mark, word) == label)
        except ValueError:
            return False

    try:
        if change(()) == mark:
            return None
        cases = {word: change(word) for word, _ in sample}

        while True:
            machine = learn_machine(change, alphabet, list(cases.items()), rng=Random(seed),
                                    max_length=max(len(word) for word, _ in sample), max_queries=UNBOUNDED, max_states=max_states)
            if machine is None:
                return None
            wrong = next((word for word, label in sample if not right(machine, word, label)), None)
            if wrong is None:
                return machine
            prefixes = [wrong[:length] for length in range(len(wrong) + 1) if wrong[:length] not in cases]
            if not prefixes:
                return None
            cases.update({prefix: change(prefix) for prefix in prefixes})
    except Exhausted:
        return None


@dataclass
class _Asking:
    """The learners' account of answers in Python."""

    query: Callable[[Word], Any]
    max_queries: int
    max_states: int
    undefined: Any = None
    seed: str = ""
    answers: dict[Word, Any] = field(default_factory=dict)
    paid: int = 0
    """Answers this learner asked for itself; ``max_queries`` bounds it over all calls."""

    def _ask(self, word: Word, labelled: Mapping[Word, Any]) -> Any:
        if word in labelled:
            return labelled[word]
        if word not in self.answers:
            if self.paid >= self.max_queries:
                raise Exhausted
            self.answers[word] = self.query(word)
            self.paid += 1
        return self.answers[word]

    @staticmethod
    def _sample(contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]
                ) -> tuple[list[tuple[Word, Any]], list[Hashable]] | None:
        if len(contract.inputs) != 1 or not keys:
            return None
        sample = [(tuple(key), label) for key, label in zip(keys, labels, strict=True)]  # type: ignore[arg-type]
        symbols = {symbol for word, _ in sample for symbol in word}
        if not symbols:
            return None
        try:
            return sample, sorted(symbols)  # type: ignore[type-var]
        except TypeError:
            return sample, sorted(symbols, key=repr)


@dataclass
class MachineLearner(_Asking):
    """A portfolio learner for contracts with one sequence input, given answers to chosen inputs.

    ``query`` answers any sequence, with ``undefined`` where the task has no
    answer. Training labels are not asked again. The alphabet is the symbols of
    the supplied keys.
    """

    def __call__(self, contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Module | None:
        prepared = self._sample(contract, keys, labels)
        if prepared is None:
            return None
        sample, alphabet = prepared
        labelled = dict(sample)
        machine = learn_machine(lambda word: self._ask(word, labelled), alphabet, sample, rng=Random(self.seed),
                                max_length=max(len(word) for word, _ in sample), max_queries=UNBOUNDED,
                                max_states=self.max_states)
        return None if machine is None else MachineExpert(contract, machine, self.undefined)


@dataclass
class DifferenceLearner(_Asking):
    """As ``MachineLearner``, for answers that count: it learns how one more symbol changes the answer.

    ``subtract`` and ``add`` give the answers' group; a ``TypeError`` from
    ``subtract`` marks a pair with no difference, and labels that cannot be
    subtracted at all make the learner decline before any query. With no answer
    on the empty sequence nothing can be rebuilt, and it declines after that one
    query. A rebuilt answer that misses a training case adds that case's prefixes
    as cases and learning repeats, until no new case is added or the queries run
    out.
    """

    add: Callable[[Any, Any], Any] | None = None
    subtract: Callable[[Any, Any], Any] | None = None

    def __call__(self, contract: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Module | None:
        prepared = self._sample(contract, keys, labels)
        if prepared is None or self.add is None or self.subtract is None:
            return None
        sample, alphabet = prepared
        labelled = dict(sample)
        mark = NO_DIFFERENCE if self.undefined is None else self.undefined
        try:
            self.subtract(sample[0][1], sample[0][1])
        except TypeError:
            return None

        def difference(word: Word) -> Any:
            if not word:
                return self._ask(word, labelled)
            try:
                return self.subtract(self._ask(word, labelled), self._ask(word[:-1], labelled))  # type: ignore[misc]
            except TypeError:
                return mark

        machine = learn_changes(difference, alphabet, sample, self.add, mark, self.seed, self.max_states)
        return None if machine is None else SummingExpert(contract, machine, self.add, mark)
