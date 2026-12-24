"""Learn a finite-state machine from answers to chosen sequences (THEORY §51).

A machine reads a sequence one symbol at a time, and the state it ends in fixes
the answer. The learner keeps an observation table: prefixes whose answers differ
after some suffix must lie in different states (``NCA.distinguished_prefixes_need_states``),
so it never builds more states than the smallest machine for the target. It
conjectures a machine, looks for a sequence the machine gets wrong among the
labelled cases and among random sequences, and adds the suffix that exposes the
error. Every distinct query is a label and is kept in ``answers`` for accounting.

A target with unboundedly many distinct answers has no finite machine
(``NCA.distinct_answers_need_states``); the learner then stops at its limits and
returns nothing. A counter is still within reach: where each symbol changes the
answer by an amount fixed by a finite control, that one-step difference is a
finite-state function (``NCA.counter_differences_follow_control``), so the same
learner learns the difference and the answer is rebuilt by adding differences
along the sequence (``NCA.differences_rebuild``).

A learned machine is a proposal: it has been compared with finitely many
sequences and must still pass independent fresh cases.
"""

from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass, field
from functools import cached_property
from random import Random
from typing import Any

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.held import Held

Word = tuple[Hashable, ...]


@dataclass(frozen=True)
class Machine:
    """Transitions from state zero and the answer held by each state."""

    transitions: dict[tuple[int, Hashable], int]
    outputs: tuple[Any, ...]

    @cached_property
    def _laid(self) -> tuple[Any, dict[Hashable, int]]:
        return _laid_out(self, ())

    def state(self, word: Sequence[Hashable]) -> int:
        """The state after reading a sequence; an unknown symbol raises ``KeyError``."""
        found = native.required("teaching").state_after(*self._laid, word)
        if found < 0:
            raise KeyError((self.state(word[:-1 - found]), word[-1 - found]))
        return found

    def run(self, word: Sequence[Hashable]) -> Any:
        return self.outputs[self.state(word)]


_NO_ANSWER = object()
"""Has the number 0 where answers are numbered, and equals none."""
_LEFT, _UNANSWERED = 1, 2
"""How the kernel's run of a machine ended, if not at the end of the sequence."""


def _laid_out(machine: Machine, refused: tuple[Any, ...], delegate: type | None = None) -> tuple[Any, dict[Hashable, int]]:
    """The machine as the kernel runs it, and the numbers of its symbols. A state whose answer is the one in ``refused``
    has none, and one whose answer is a ``delegate`` has a helper's."""
    symbols: dict[Hashable, int] = {}
    return native.required("teaching").machine_runner(machine.transitions, symbols, machine.outputs, refused, delegate, "helper"), symbols


def composed(paid: Sequence[tuple[Word, Any]], refused: Sequence[tuple[Word, Any]] = (), *,
             budget: int = 20000) -> Machine | None:
    """A machine whose states are the answers themselves, right on every paid sequence (THEORY §62).

    ``paid`` holds sequences with the answer each was paid for, and ``refused`` sequences with an answer each
    was not paid for. The machine starts in a state of its own and each symbol moves it from the answer held
    so far to another (``NCA.answers_serve_as_states``); the moves are searched in the order the shortest
    sequences meet them, a move that keeps the answer tried first. A sequence that meets a move no paid
    sequence met raises ``KeyError`` when run: nothing is known of it (``NCA.moves_agreeing_where_visited_agree``).
    Returns nothing where no such machine fits, as for answers a longer sequence can take apart again
    (``NCA.side_of_a_sum_is_not_carried``), or where ``budget`` tables are tried without one fitting.
    """
    kernel = native.required("teaching")
    symbols: dict[Hashable, int] = {}
    numbers, answers = {_NO_ANSWER: 0}, [None]  # type: tuple[dict[Any, int], list[Any]]
    right = kernel.numbered_sequences(list(map(tuple, paid)), symbols, numbers, answers, True)
    count = len(answers) - 1
    wrong = kernel.numbered_sequences(list(map(tuple, refused)), symbols, numbers, answers, True)
    return _found(kernel, lambda: kernel.compose(right, wrong, count, budget), list(symbols), answers)


class Exhausted(Exception):
    """A query or state limit was reached, or the answers contradict each other."""


def learn_machine(query: Callable[[Word], Any], alphabet: Sequence[Hashable], sample: Sequence[tuple[Word, Any]], *,
                  rng: Random, max_length: int, max_queries: int, max_states: int, checks: int = 100,
                  answers: dict[Word, Any] | None = None) -> Machine | None:
    """A machine agreeing with the sample and with ``checks`` random sequences, or ``None`` at a limit.

    The first closure also stops once it holds more states than the sample has
    distinct labels plus one: with no suffix yet, states are distinct answers,
    and more of them than the evidence shows marks a target outside the class.
    This saves labels and can only lose a task, never admit one.
    """
    if not alphabet or any(type(limit) is not int or limit < 1 for limit in (max_queries, max_states)):
        raise ValueError("an alphabet and positive limits are required")
    known = answers if answers is not None else {}
    return _learned_machine(query, alphabet, sample, rng, max_length, max_queries, max_states, checks, known, len(known), known)


def _learned_machine(query: Callable[[Word], Any], alphabet: Sequence[Hashable], sample: Sequence[tuple[Word, Any]], rng: Random,
                     max_length: int, max_queries: int, max_states: int, checks: int, known: dict[Word, Any], spent: int,
                     kept: dict[Word, Any]) -> Machine | None:
    """``known`` need not be asked for, ``spent`` answers were asked for before, and what is asked for is ``kept``."""
    caller = _Caller(alphabet, max_length)
    asked = caller.asked(query, kept, rng)
    return _found(caller.kernel, lambda: caller.kernel.question_machine(
        caller.alphabet, max_queries, max_states, checks, caller.sequences(list(map(tuple, sample))),
        caller.sequences(list(known.items())), spent, asked), caller.names, caller.answers)


def learn_changes(change: Callable[[Word], Any], alphabet: Sequence[Hashable], sample: Sequence[tuple[Word, Any]],
                  add: Callable[[Any, Any], Any], mark: Any, seed: str, max_states: int) -> Machine | None:
    """A machine of what one more symbol changes in the answer, whose sum along every sequence of the sample is its label.

    ``change`` gives what the last symbol of a sequence changed, ``mark`` where that is nothing one can add, and the
    answer itself of the empty sequence; with none there nothing can be rebuilt. It is asked once for each sequence.
    One whose sum is wrong, or where ``add`` raises ``ValueError``, adds its prefixes as cases and learning repeats,
    until all are right or no case is new.
    """
    caller = _Caller(alphabet, _longest(sample))
    asked = caller.asked(change, None, Random(seed), add, seed)
    return _found(caller.kernel, lambda: caller.kernel.question_changes(
        caller.alphabet, UNBOUNDED, max_states, 100, caller.sequences(list(sample)), caller.number(mark), asked),
        caller.names, caller.answers)


def _longest(sample: Sequence[tuple[Word, Any]]) -> int:
    return len(max(sample, key=lambda case: len(case[0]))[0])


class _Caller:
    """The numbers of a caller's symbols and answers, and what the kernel calls while it learns a machine."""

    def __init__(self, alphabet: Sequence[Hashable], max_length: int) -> None:
        self.kernel = native.required("teaching")
        self.names = list(dict.fromkeys(alphabet))
        self._symbols = dict(zip(self.names, range(len(self.names)), strict=True))
        self.alphabet = list(map(self._symbols.__getitem__, alphabet))
        self._numbers: dict[Any, int] = {_NO_ANSWER: 0}
        self.answers: list[Any] = [_NO_ANSWER]
        self._max_length = max_length

    def number(self, answer: Any) -> int:
        self.sequences([((), answer)])
        return self._numbers[answer]

    def sequences(self, pairs: list[tuple[Word, Any]]) -> Any:
        """The kernel's rows of sequences with their answers; a symbol outside the alphabet has no number."""
        return self.kernel.numbered_sequences(pairs, self._symbols, self._numbers, self.answers, False)

    def asked(self, query: Callable[[Word], Any], kept: dict[Word, Any] | None, rng: Random,
              add: Callable[[Any, Any], Any] | None = None, seed: str = "") -> tuple[Any, ...]:
        """What the kernel calls, in the order in which it reads it (``QuestionsHeld``)."""
        return (query, kept, self.names, self._numbers, self.answers, rng.randint, (0, self._max_length), rng.choice,
                (range(len(self.alphabet)),), rng.seed, (seed,), add, ValueError)


def _found(kernel: Any, learn: Callable[[], Any], symbols: list[Hashable], answers: list[Any]) -> Machine | None:
    """The machine that the kernel found, or ``None`` where it reached a limit or none fits."""
    transitions: dict[tuple[int, Hashable], int] = {}
    outputs: list[Any] = []
    try:
        kernel.write_machine(learn(), symbols, answers, transitions, outputs)
    except Exhausted:
        return None
    except kernel.MachineError as error:
        if error.variant != "Exhausted":
            raise
        return None
    return Machine(transitions, tuple(outputs))


UNBOUNDED = 1 << 62
NO_DIFFERENCE = ("no difference",)


class MachineExpert:
    """A learned machine over one sequence input; unknown symbols and marked answers are refused."""

    def __init__(self, contract: Contract, machine: Machine, undefined: Any = None) -> None:
        self.machine, self.undefined = machine, undefined
        self.manifest = Manifest("learned.machine", "1", contract, effects=frozenset())

    def invoke(self, values: Sequence[Hashable]) -> Any:
        try:
            answer = self.machine.run(values)
        except KeyError as error:
            raise ValueError("the sequence has a symbol the machine never saw") from error
        if self.undefined is not None and answer == self.undefined:
            raise ValueError("the machine has no answer for this sequence")
        return answer


@dataclass(frozen=True)
class Delegate:
    """An answer that is whatever the helper at this position answers on the sequence so far."""

    helper: int


Helper = Callable[[Word], Any]
"""Answers a sequence, or raises ``ValueError`` where it has no answer; it must have no effects."""


class StepwiseExpert(Held, settled=("machine", "undefined")):
    """A learned machine answering after every symbol: the answers along one sequence, in order.

    A state whose answer is a ``Delegate`` gives the answer of that helper on the
    sequence read so far. A helper's refusal is the expert's refusal.
    """

    def __init__(self, contract: Contract, machine: Machine, undefined: Any = None,
                 helpers: Sequence[Helper] = ()) -> None:
        self.machine, self.undefined, self.helpers = machine, undefined, tuple(helpers)
        self.manifest = Manifest("learned.stepwise", "1", contract, effects=frozenset())
        self._laid = _laid_out(machine, () if undefined is None else (undefined,), Delegate)

    def invoke(self, values: Sequence[Hashable]) -> tuple[Any, ...]:
        answers: list[Any] = []
        ended = native.required("teaching").answer_steps(*self._laid, values, self.machine.outputs, self.helpers, answers)
        if ended == _LEFT:
            raise ValueError("the sequence leaves what the machine saw")
        if ended == _UNANSWERED:
            raise ValueError("the machine has no answer for this sequence")
        return tuple(answers)


class SummingExpert(Held, settled=("add", "machine", "undefined")):
    """A machine of one-step differences; the answer adds them to the answer on the empty sequence."""

    def __init__(self, contract: Contract, machine: Machine, add: Callable[[Any, Any], Any], undefined: Any) -> None:
        self.machine, self.add, self.undefined = machine, add, undefined
        self.manifest = Manifest("learned.counter", "1", contract, effects=frozenset())
        self._laid = _laid_out(machine, (undefined,))

    def invoke(self, values: Sequence[Hashable]) -> Any:
        total = [self.machine.outputs[0]]
        ended = native.required("teaching").sum_steps(*self._laid, values, self.machine.outputs, self.add, total)
        if ended == _LEFT:
            raise ValueError("the sequence has a symbol the machine never saw")
        if ended == _UNANSWERED:
            raise ValueError("the machine has no answer for this sequence")
        return total[0]


@dataclass
class _Asking:
    """Answers to chosen inputs, paid for once: ``answers`` may be shared between learners of one task."""

    query: Callable[[Word], Any]
    max_queries: int
    max_states: int
    undefined: Any = None
    seed: str = ""
    answers: dict[Word, Any] = field(default_factory=dict)
    paid: int = 0
    """Answers this learner asked for itself; ``max_queries`` bounds it over all calls."""

    def _learned(self, learn: Callable[[dict[Word, Any]], Machine | None], sample: list[tuple[Word, Any]]) -> Machine | None:
        """What is learned with the sample's labels known beside the answers, and what it asked for paid."""
        held = len(self.answers)
        try:
            return learn(self.answers | dict(sample))
        finally:
            self.paid += len(self.answers) - held

    def _account(self) -> tuple[int, int]:
        """The most answers, as the kernel takes it, and how many are gone. It wants at least one, and with none left asks none."""
        most = max(1, min(self.max_queries, UNBOUNDED))
        return most, max(self.paid, most) if self.max_queries < 1 else min(self.paid, UNBOUNDED)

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
        most, spent = self._account()
        machine = self._learned(lambda known: _learned_machine(
            self.query, alphabet, sample, Random(self.seed), _longest(sample), most, self.max_states,
            100, known, spent, self.answers), sample)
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
        mark = NO_DIFFERENCE if self.undefined is None else self.undefined
        try:
            self.subtract(sample[0][1], sample[0][1])
        except TypeError:
            return None
        most, spent = self._account()
        caller = _Caller(alphabet, _longest(sample))
        asked = (*caller.asked(self.query, self.answers, Random(self.seed), self.add, self.seed), self.subtract, TypeError)
        machine = self._learned(lambda known: _found(caller.kernel, lambda: caller.kernel.question_differences(
            caller.alphabet, most, self.max_states, 100, caller.sequences(sample), caller.sequences(list(known.items())),
            spent, caller.number(mark), asked), caller.names, caller.answers), sample)
        return None if machine is None else SummingExpert(contract, machine, self.add, mark)
