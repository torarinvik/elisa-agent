"""Native learning and running of machines against their Python references: every machine, question, answer and refusal."""

from __future__ import annotations

import random
from collections.abc import Callable, Hashable
from typing import Any

import pytest
from reference import state_machine as reference
from repeated import growth

from nca import native
from nca.abi import Contract
from nca.learning import state_machine
from nca.learning.state_machine import Delegate, Exhausted, Machine, StepwiseExpert, SummingExpert, Word

pytestmark = pytest.mark.skipif(native.load("teaching") is None, reason="needs the native teaching kernel")
SEQUENCE, SAID = "seq[sha256:" + "0" * 64 + "]", "seq[sha256:" + "1" * 64 + "]"
CONTRACT = Contract((SEQUENCE,), SAID)
ANSWERS: tuple[Any, ...] = (0, "a", None, (1,), 2.5)


def outcome(call: Callable[[], Any]) -> Any:
    try:
        return call()
    except (ValueError, KeyError, LookupError, TypeError) as error:
        return type(error), error.args


class Target:
    """A hidden machine over made-up symbols, sometimes one that counts, and a record of what was asked of it."""

    def __init__(self, seed: int) -> None:
        source = self.source = random.Random(seed)
        states = source.randint(1, 6)
        self.alphabet: list[Hashable] = source.sample([0, 1, "x", (2,), None], source.randint(1, 4))
        self.moves = {(state, symbol): source.randrange(states) for state in range(states) for symbol in self.alphabet}
        self.outputs = [source.choice(ANSWERS[:source.randint(1, 5)]) for _ in range(states)]
        self.steps = [source.choice((0, 1, -1, 2, None)) if source.random() < .3 else source.randrange(3) for _ in range(states)]
        self.counts = source.random() < .2
        self.fails = source.choice((None, None, None, source.randint(1, 60)))
        self.asked: list[Word] = []

    def word(self, most: int = 7) -> Word:
        return tuple(self.source.choices(self.alphabet, k=self.source.randint(0, most)))

    def label(self, word: Word) -> Any:
        state = 0
        for symbol in word:
            state = self.moves[state, symbol]
        return (self.outputs[state], len(word)) if self.counts else self.outputs[state]

    def change(self, word: Word) -> Any:
        state = 0
        for symbol in word:
            state = self.moves[state, symbol]
        self.note(word)
        return "nothing" if self.steps[state] is None else self.steps[state]

    def note(self, word: Word) -> None:
        if word in self.asked:
            return
        self.asked.append(word)
        if len(self.asked) == self.fails:
            raise self.source.choice((LookupError("asked too often"), Exhausted()))

    def query(self, word: Word) -> Any:
        self.note(word)
        return self.label(word)


def questioned(module: Any, seed: int) -> Any:
    """Everything that learning a machine from chosen sequences gives and leaves."""
    target = Target(seed)
    source, rng = target.source, random.Random(seed)
    sample = [(word, target.label(word)) for word in [target.word() for _ in range(source.randint(1, 8))]]
    if source.random() < .3:
        sample.insert(0, (("unheard of",), 0))
    if source.random() < .2:
        sample.append((target.word(), "contradiction"))
    alphabet = target.alphabet + target.alphabet[:source.randrange(2)]
    known = None if source.random() < .5 else {word: target.label(word) for word in [target.word() for _ in range(5)]}
    if known is not None and source.random() < .3:
        known["unheard of",] = 3
    machine = outcome(lambda: module.learn_machine(
        target.query, alphabet, sample, rng=rng, max_length=source.randrange(9), max_queries=source.choice((3, 20, 1000)),
        max_states=source.choice((2, 20)), checks=source.choice((0, 5, 100)), answers=known))
    return machine, target.asked, known, rng.random()


def changed(module: Any, seed: int) -> Any:
    """What learning the changes along sequences gives, and the machine's sums."""
    target = Target(seed)
    source = target.source

    def add(total: Any, change: Any) -> Any:
        if total == 9:
            raise ValueError("no more than nine")
        return total + change

    def label(word: Word) -> Any:
        total: Any = 0
        for length in range(len(word) + 1):
            state = 0
            for symbol in word[:length]:
                state = target.moves[state, symbol]
            total = "nothing" if target.steps[state] is None or total == "nothing" else total + target.steps[state]
        return total

    sample = [(word, label(word)) for word in [target.word() for _ in range(source.randint(1, 8))]]
    if source.random() < .2:
        sample.append((target.word(), 77))
    return outcome(lambda: module.learn_changes(target.change, target.alphabet, sample, add, "nothing", str(seed),
                                                source.choice((2, 20)))), target.asked


@pytest.mark.parametrize("seeds", range(8))
def test_learners_ask_and_conclude_what_the_references_do(seeds: int) -> None:
    for seed in range(1000 * seeds, 1000 * seeds + 150):
        assert questioned(state_machine, seed) == questioned(reference, seed), seed
        assert changed(state_machine, seed) == changed(reference, seed), seed


def bought(module: Any, seed: int) -> Any:
    """What the two learners of one task conclude, ask for, keep and pay, called again and again with one account."""
    target = Target(seed)
    source = target.source
    undefined = source.choice((None, "nothing"))

    def label(word: Word) -> Any:
        if not word and undefined is not None and seed % 3 == 0:
            return undefined
        told = target.label(word)
        return sum(target.steps[at % len(target.steps)] or 0 for at in range(len(word))) if target.counts else told

    def query(word: Word) -> Any:
        target.asked.append(word)
        if len(target.asked) == target.fails:
            raise source.choice((LookupError("asked too often"), Exhausted()))
        return label(word)

    def add(total: Any, change: Any) -> Any:
        if total == 9:
            raise ValueError("no more than nine")
        return total + change

    def subtract(answer: Any, before: Any) -> Any:
        if answer == 2.5:
            raise ValueError("cannot be taken apart")
        return answer - before

    answers: dict[Word, Any] = {target.word(): 0} if source.random() < .2 else {}
    limits = [(source.choice((0, 3, 20, 1000)), source.choice((2, 20))) for _ in range(2)]
    learners = (module.MachineLearner(query, *limits[0], undefined, str(seed), answers),
                module.DifferenceLearner(query, *limits[1], undefined, str(seed), answers, add=add, subtract=subtract))
    told = []
    for learner in (*learners, *learners[::-1]):
        words = [target.word() for _ in range(source.randint(0, 6))]
        labels = [label(word) for word in words]
        if labels and source.random() < .1:
            words.append(words[0])
            labels.append(7)
        expert = outcome(lambda learner=learner, words=words, labels=labels: learner(CONTRACT, words, labels))
        told.append(((type(expert), expert.machine) if hasattr(expert, "machine") else expert, learner.paid, dict(answers)))
    return told, target.asked


@pytest.mark.parametrize("seeds", range(8))
def test_learners_buy_answers_as_the_references_do(seeds: int) -> None:
    for seed in range(1000 * seeds, 1000 * seeds + 150):
        assert bought(state_machine, seed) == bought(reference, seed), seed


@pytest.mark.parametrize("seeds", range(8))
def test_a_composed_machine_and_its_moves_are_those_of_the_reference(seeds: int) -> None:
    for seed in range(1000 * seeds, 1000 * seeds + 300):
        target = Target(seed)
        source = target.source
        paid = [(word, target.label(word)) for word in [target.word(4) for _ in range(source.randint(0, 7))]]
        refused = [(target.word(4), source.choice((*ANSWERS, "other"))) for _ in range(source.randrange(3))]
        budget = source.choice((0, 1, 5, 200))
        made, wanted = (module.composed(paid, refused, budget=budget) for module in (state_machine, reference))
        assert made == wanted and (made is None or list(made.transitions) == list(wanted.transitions)), seed


@pytest.mark.parametrize("seeds", range(8))
def test_experts_answer_and_refuse_as_the_references_do(seeds: int) -> None:
    def add(total: Any, change: Any) -> Any:
        if len(str(total)) > 20:
            raise LookupError("too long")
        return f"{total}{change}"

    def helper(history: Word) -> Any:
        if len(history) == 4:
            raise ValueError("the helper has no answer")
        return len(history)

    for seed in range(1000 * seeds, 1000 * seeds + 300):
        target = Target(seed)
        source = target.source
        outputs = tuple([source.choice((*target.outputs, Delegate(0), Delegate(1))) for _ in target.outputs])
        machine = Machine({move: following for move, following in target.moves.items() if source.random() < .9}, outputs)
        undefined = source.choice((None, source.choice(target.outputs)))
        word = (*target.word(), *(("unheard of",) if source.random() < .2 else ()))
        values = source.choice((word, list(word)))
        helpers = (helper, helper)
        assert outcome(lambda: machine.state(word)) == outcome(lambda: reference.state(machine, word)), seed
        assert outcome(lambda: StepwiseExpert(CONTRACT, machine, undefined, helpers).invoke(values)) == outcome(
            lambda: reference.stepwise(machine, undefined, helpers, values)), seed
        assert outcome(lambda: SummingExpert(CONTRACT, machine, add, undefined).invoke(values)) == outcome(
            lambda: reference.summed(machine, add, undefined, values)), seed


PREPARE = """
from random import Random
from nca.abi import Contract
from nca.learning.state_machine import Delegate, Machine, StepwiseExpert, composed, learn_changes, learn_machine
machine = Machine({(s, x): (s * 2 + x) % 9 for s in range(9) for x in (0, 1)}, (*range(8), Delegate(0)))
words = [tuple(Random(n).choices((0, 1), k=n % 12)) for n in range(40)]
sample = [(word, machine.state(word)) for word in words]
contract = Contract(("seq[sha256:" + "0" * 64 + "]",), "seq[sha256:" + "1" * 64 + "]")
"""


@pytest.mark.parametrize("step", (
    "learn_machine(machine.state, (0, 1), sample, rng=Random(number), max_length=8, max_queries=9999, max_states=50)",
    "composed(sample, budget=50)", "StepwiseExpert(contract, machine, None, (len,)).invoke(words[number % 40])"))
def test_long_use_takes_no_more_memory(step: str) -> None:
    assert growth(PREPARE, step, 100, 600) < .1
