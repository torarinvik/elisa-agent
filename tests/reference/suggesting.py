"""Asking an oracle, and walking through what a witness suggests, as they were in Python, to compare the native ones with."""

from array import array
from collections.abc import Callable, Generator, Iterator
from typing import Any

from nca.abi import Contract, Manifest, Term, format_type, match_type, parse_type
from nca.learning.references import questions as engine
from nca.learning.witness import VALUE_KINDS, Decomposition, Need, Progress, Request, Specification
from nca.objects import loaders


class QuerySession:
    def __init__(self, oracle: Callable[[tuple[Any, ...]], Any], limit: int,
                 target: Specification | None = None) -> None:
        if type(limit) is not int or limit < 0:
            raise ValueError("query limit must be nonnegative and accounting must be fresh")
        self.oracle, self.limit, self.target = oracle, limit, target
        self._kernel: Any = engine
        self._account = self._kernel.question_account(limit)
        self._values = self._kernel.value_table()
        self._answers: list[tuple[tuple[Any, ...], Any]] = []

    @property
    def labels(self) -> int:
        """How many questions the oracle was asked."""
        return self._kernel.question_labels(self._account)

    @property
    def reserved(self) -> int:
        """How many labels batches under way still hold."""
        return self._kernel.questions_reserved(self._account)

    @property
    def answered(self) -> list[tuple[tuple[Any, ...], Any]]:
        """The inputs asked and their answers, in order."""
        return list(self._answers)

    def bind(self, target: Specification) -> None:
        """Fix the original task goal before nested subgoals are searched."""
        if self.target is not None and self.target is not target:
            raise ValueError("query session is bound to a different task goal")
        self.target = target

    def ask(self, need: Need, target: Specification) -> tuple[Any, ...] | None:
        steps = self.ask_steps(need, target)
        while True:
            try:
                next(steps)
            except StopIteration as done:
                return done.value

    def ask_steps(self, need: Need, target: Specification) -> Generator[None, None, tuple[Any, ...] | None]:
        """Reserve a whole batch and issue at most one oracle call per step."""
        if self.target is not None and self.target is not target:
            return None
        self.bind(target)
        if any(len(inputs) != len(target.contract.inputs) for inputs in need.inputs):
            raise ValueError("query inputs must match the task scope")
        kernel, account = self._kernel, self._account
        questions = array("q", [kernel.value_number(self._values, inputs, VALUE_KINDS) for inputs in need.inputs])
        if not kernel.questions_fit(account, questions):
            return None
        batch = kernel.begin_questions(account, questions)
        try:
            while (place := kernel.next_question(account, batch)) >= 0:
                inputs = need.inputs[place]
                self._answers.append((inputs, self.oracle(inputs)))
                kernel.keep_answer(account, batch, len(self._answers) - 1)
                yield None
            return tuple(self._answers[number][1] for number in kernel.question_answers(batch))
        finally:
            kernel.release_questions(account, batch)


def decomposition_steps(manifest: Manifest, request: Request, queries: Any = None) -> Iterator[Decomposition | None]:
    if manifest.witness is None:
        return
    pattern = manifest.contract
    expert = request.expert
    if (len(pattern.inputs) != len(expert.inputs) or len(pattern.slots) != len(expert.slots)
            or any(len(a[0]) != len(b[0]) for a, b in zip(pattern.slots, expert.slots, strict=True))):
        raise ValueError("expert contract is not an instance of the manifest")
    patterns = (*pattern.inputs, pattern.output,
                *(typ for inputs, output in pattern.slots for typ in (*inputs, output)))
    ground = (*expert.inputs, expert.output,
              *(typ for inputs, output in expert.slots for typ in (*inputs, output)))
    binding: dict[str, Term] = {}
    if (not all(match_type(parse_type(left), parse_type(right), binding)
                for left, right in zip(patterns, ground, strict=True))
            or pattern.instance(tuple(sorted((name, format_type(value)) for name, value in binding.items()))) != expert):
        raise ValueError("expert contract is not an instance of the manifest")
    provider = loaders.resolve(manifest.witness)
    source = iter(provider(request))
    pending: Any = None
    sending = False
    denied = False
    while True:
        try:
            if sending:
                send = getattr(source, "send", None)
                if send is None:
                    raise TypeError("a querying witness must support response delivery")
                candidate = send(pending)
                sending = False
            else:
                candidate = next(source)
        except StopIteration:
            return
        if isinstance(candidate, Need):
            _checked_need(candidate)
            if denied:
                return
            if queries is None:
                pending = None
                yield None
            else:
                pending = yield from queries.ask_steps(candidate, request.target)
            denied = pending is None
            sending = True
            continue
        if isinstance(candidate, Progress):
            yield None
            continue
        yield _checked(candidate, request)


def decompositions(manifest: Manifest, request: Request, queries: Any = None) -> Iterator[Decomposition]:
    for candidate in decomposition_steps(manifest, request, queries):
        if candidate is not None:
            yield candidate


def _checked_need(need: Need) -> Need:
    if not need.inputs:
        raise ValueError("witness query must contain at least one input")
    return need


def _checked(candidate: Any, request: Request) -> Decomposition:
    if not isinstance(candidate, Decomposition):
        raise TypeError("witness must return Decomposition values")
    expected_inputs = tuple(Contract(request.target.contract.inputs, typ)
                            for typ in request.expert.inputs)
    expected_slots = tuple(Contract(inputs, output) for inputs, output in request.expert.slots)
    if (tuple(goal.contract for goal in candidate.inputs) != expected_inputs
            or tuple(goal.contract for goal in candidate.slots) != expected_slots):
        raise ValueError("witness subgoals do not match the expert's contract")
    if any(goal.required for goal in candidate.slots):
        raise ValueError("witness slots cannot require parameter positions")
    return candidate
