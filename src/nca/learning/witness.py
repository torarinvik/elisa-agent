"""Typed, proposal-only witness specifications for composition search.

Witnesses are supplied by expert packages. Their suggestions are not
certificates: callers must validate candidate routes on independent cases.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Generator, Iterable, Iterator, Sequence
from dataclasses import dataclass
from functools import lru_cache
from typing import Any

from nca import native
from nca.abi import (Contract, Manifest, Message, Module, Term, TypeId, canonical_type,
                     format_type, match_type, parse_type, type_variables)
from nca.learning.references import questions as question_reference
from nca.objects import loaders
from nca.planner import Apply, Given, Plan, uses
from nca.planner.route_planner import contract_text
from nca.router import infer
from nca.runtime import BudgetExceeded, UnresolvedRequest, execute
from nca.workspace import Workspace

VALUE_KINDS = (type(None), bool, int, float, str, bytes, tuple, list, dict)
"""The types of the values whose equality the kernel can tell, in its order."""

MOST_NESTED = 1000
"""How many goals may nest in one search by suggestions."""

_FAILURES = (BudgetExceeded, UnresolvedRequest, ValueError, TypeError, IndexError, KeyError)
"""What a route may raise on an example that it does not answer."""


@dataclass(frozen=True)
class Example:
    """One desired output on an ordered tuple of inputs."""

    inputs: tuple[Any, ...]
    output: Any


@dataclass(frozen=True)
class Specification:
    """A ground route goal and the examples it should satisfy."""

    contract: Contract
    examples: tuple[Example, ...]
    required: frozenset[int] = frozenset()

    def __post_init__(self) -> None:
        if self.contract.slots or self.contract.variables:
            raise ValueError("witness goals must be ground and slot-free")
        if any(len(example.inputs) != len(self.contract.inputs) for example in self.examples):
            raise ValueError("witness examples must match their input scope")
        if (not isinstance(self.required, frozenset) or
                any(type(index) is not int or not 0 <= index < len(self.contract.inputs) for index in self.required)):
            raise ValueError("required positions must be in the input scope")


@dataclass(frozen=True)
class Request:
    """A target plus an instantiated expert contract and optional argument values.

    Each arguments row contains that expert's ordinary input values for the
    corresponding target example. The rows are proposals, not observations
    of hidden intermediate labels. ``agree`` is the caller's declared output
    comparison and does not establish equivalence for internal representations.
    """

    target: Specification
    expert: Contract
    arguments: tuple[tuple[Any, ...], ...] | None = None
    agree: Callable[[Any, Any], bool] = lambda left, right: bool(left == right)

    def __post_init__(self) -> None:
        if self.expert.variables or self.expert.output != self.target.contract.output:
            raise ValueError("expert must be ground and produce the target type")
        if self.arguments is not None and (len(self.arguments) != len(self.target.examples)
                or any(len(row) != len(self.expert.inputs) for row in self.arguments)):
            raise ValueError("argument proposals must match examples and expert inputs")


@dataclass(frozen=True)
class Decomposition:
    """Subgoals for ordinary inputs and higher-order slots, in contract order."""

    inputs: tuple[Specification, ...]
    slots: tuple[Specification, ...]


@dataclass(frozen=True)
class Need:
    """A witness request for final answers on ordered task inputs."""

    inputs: tuple[tuple[Any, ...], ...]


@dataclass(frozen=True)
class Progress:
    """A cooperative provider checkpoint that is not a decomposition."""


class QuerySession:
    """Budget and account for proposal labels from a caller-supplied oracle.

    This oracle must be separate from every fresh certification stream. Only
    the original task goal can use it; nested subgoal queries are refused.
    A denied batch returns ``None`` without calling the oracle. Calls are
    charged before execution, including calls that raise. The oracle must be
    deterministic: an input answered before is answered from the session's
    record without another call or label. Inputs without a safe value key are
    always asked. The account is native; the session keeps the answers.
    """

    def __init__(self, oracle: Callable[[tuple[Any, ...]], Any], limit: int,
                 target: Specification | None = None) -> None:
        if type(limit) is not int or limit < 0:
            raise ValueError("query limit must be nonnegative and accounting must be fresh")
        self.oracle, self.limit, self.target = oracle, limit, target
        self._kernel: Any = native.load("searches") or question_reference
        self._account = self._kernel.question_account(min(limit, _MOST))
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


class SearchStats:
    """Work charged by witness search, excluding caller-owned callbacks.

    ``path`` names the experts whose witnesses are being asked within each other. A native
    search writes its counts where this reads them, so they are current during a callback.
    """

    def __init__(self, expansions: int = 0, evaluations: int = 0, path: tuple[str, ...] = ()) -> None:
        self._names: Sequence[str] = path
        self._counts = array("q", [expansions, evaluations, len(path), *range(len(path))])

    @property
    def expansions(self) -> int:
        return self._counts[0]

    @expansions.setter
    def expansions(self, count: int) -> None:
        self._counts[0] = count

    @property
    def evaluations(self) -> int:
        return self._counts[1]

    @evaluations.setter
    def evaluations(self, count: int) -> None:
        self._counts[1] = count

    @property
    def path(self) -> tuple[str, ...]:
        return tuple(self._names[place] for place in self._counts[3:3 + self._counts[2]])

    @path.setter
    def path(self, path: tuple[str, ...]) -> None:
        self._names = path
        self._counts[2:] = array("q", [len(path), *range(len(path))])

    def _shared(self, names: Sequence[str], nested: int) -> array[int]:
        """The counts with room for the numbers in ``names`` of ``nested`` experts within each other."""
        self._names = names
        self._counts = array("q", [self.expansions, self.evaluations]) + array("q", bytes(8 * (nested + 1)))
        return self._counts

    def __eq__(self, other: object) -> bool:
        return isinstance(other, SearchStats) and self._shown() == other._shown()

    __hash__ = None  # type: ignore[assignment]

    def __repr__(self) -> str:
        return "SearchStats(expansions={}, evaluations={}, path={!r})".format(*self._shown())

    def _shown(self) -> tuple[int, int, tuple[str, ...]]:
        return self.expansions, self.evaluations, self.path


def decomposition_steps(manifest: Manifest, request: Request,
                        queries: QuerySession | None = None) -> Iterator[Decomposition | None]:
    """Call a declared witness and reject suggestions with mismatched scopes.

    Missing witnesses yield no suggestions, allowing a search to fall back to
    enumeration. Semantic soundness of suggestions is a witness obligation;
    the function neither evaluates nor admits a resulting route.
    """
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


def decompositions(manifest: Manifest, request: Request,
                   queries: QuerySession | None = None) -> Iterator[Decomposition]:
    """Return decompositions while consuming cooperative progress events."""
    for candidate in decomposition_steps(manifest, request, queries):
        if candidate is not None:
            yield candidate


def _checked_need(need: Need) -> Need:
    if not need.inputs:
        raise ValueError("witness query must contain at least one input")
    return need


def _checked(candidate: Any, request: Request) -> Decomposition:
    """A suggestion whose goals are those of the requested expert's inputs and slots."""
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


_MOST = (1 << 63) - 1
_ENDED, _SUGGESTED, _PROGRESSED, _ASKED = range(4)


@lru_cache(maxsize=64)
def _read_experts(contracts: str, witnesses: bytes, universe: str) -> Any:
    kernel = native.load("searches")
    assert kernel is not None
    return kernel.read_proposal_experts(contracts.encode(), witnesses, universe.encode())


class _Caller:
    """What a native search by suggestions asks of its caller: the caller's experts, witnesses and values.

    The kernel numbers goals and keeps how goals, hints and witnesses nest; each list here holds the caller's
    objects by those numbers, and is cut back where the kernel numbers anew.
    """

    def __init__(self, kernel: Any, modules: Sequence[Module], target: Specification, execution_budget: int,
                 fallback: Callable[[Specification, int], Plan | None],
                 hints: Callable[[Module, Contract, Specification], Iterable[tuple[tuple[Any, ...], ...]]] | None,
                 queries: QuerySession | None, charge: Callable[[], bool] | None,
                 agree: Callable[[Any, Any], bool]) -> None:
        self.kernel, self.modules, self.execution_budget = kernel, modules, execution_budget
        self.fallback, self.hints, self.queries, self.charge, self.agree = fallback, hints, queries, charge, agree
        self.names = [sorted(module.manifest.contract.variables) for module in modules]
        self.types: list[TypeId] = []
        self.values = kernel.value_table()
        self.goals = [target]
        self.messages: list[tuple[tuple[Message, ...], ...] | None] = [None]
        self.plans: list[Plan] = []
        self.route: Plan | None = None
        self.hinted: list[tuple[Iterator[tuple[tuple[Any, ...], ...]], tuple[tuple[Any, ...], ...] | None]] = []
        self.witnesses: list[tuple[Iterator[Any], Request, Any]] = []
        self.reply = array("q")
        self.answers = (self._charge, self._evaluate, self._hints, self._hint, self._suggest, self._next,
                        self._answer, self._leave, self._fall_back)

    def ask(self, question: int, words: memoryview) -> int:
        return self.answers[question](words)

    def name(self, text: memoryview) -> int:
        self.types += bytes(text).decode().split()
        return 0

    def key(self, goal: Specification) -> int:
        """The number of the goal's examples, the same for equal ones, or -1 where the kernel cannot compare them."""
        return self.kernel.value_number(self.values, [(example.inputs, example.output) for example in goal.examples],
                                        VALUE_KINDS)

    def plan(self, route: Sequence[int], inputs: Sequence[TypeId]) -> Plan:
        """The plan that a route's words write (``nca/native/searches/proposal_goals.elisa.inc``)."""
        words = iter(route)

        def decoded(scope: Sequence[TypeId]) -> Plan:
            word = next(words)
            if word < 0:
                return Given(scope[-1 - word], -1 - word)
            if word >= len(self.modules):
                return self.plans[word - len(self.modules)]
            binding = tuple([(name, self.types[next(words)]) for name in self.names[word]])
            instance = self.modules[word].manifest.contract.instance(binding)
            arguments = tuple([decoded(scope) for _ in instance.inputs])
            return Apply(self.modules[word], arguments, tuple([decoded(slot) for slot, _ in instance.slots]), binding)
        return decoded(inputs)

    def _charge(self, words: memoryview) -> int:
        assert self.charge is not None
        try:
            return bool(self.charge())
        except _FAILURES:
            if words[0]:
                return 0
            raise

    def _evaluate(self, words: memoryview) -> int:
        number, index = words[0], words[1]
        goal = self.goals[number]
        messages = self.messages[number]
        if messages is None:
            messages = self.messages[number] = tuple([
                tuple([Message(typ, value, "witness-input", message_id=f"{place}:{position}")
                       for position, (typ, value) in enumerate(zip(goal.contract.inputs, example.inputs, strict=True))])
                for place, example in enumerate(goal.examples)])
        if index == 0:
            self.route = self.plan(words[2:].tolist(), goal.contract.inputs)
        assert self.route is not None
        try:
            result = execute(self.route, messages[index], Workspace(), self.execution_budget).payload
            return bool(self.agree(result, goal.examples[index].output))
        except _FAILURES:
            return 0

    def _instance(self, words: Sequence[int]) -> Contract:
        """The contract of an expert at the types that follow its number."""
        return self.modules[words[0]].manifest.contract.instance(
            tuple([(name, self.types[word]) for name, word in zip(self.names[words[0]], words[1:], strict=True)]))

    def _hints(self, words: memoryview) -> int:
        assert self.hints is not None
        number, level, *head = words.tolist()
        del self.hinted[level:]
        found = self.hints(self.modules[head[0]], self._instance(head), self.goals[number])
        # The caller's hints begin when the first is wanted.
        self.hinted.append(((hint for hints in (found,) for hint in hints), None))
        return 0

    def _hint(self, words: memoryview) -> int:
        level = words[0]
        source, _ = self.hinted[level]
        for hint in source:
            self.hinted[level] = (source, hint)
            return 1
        return 0

    def _suggest(self, words: memoryview) -> int:
        level, first, number, hinted, *head = words.tolist()
        module, goal = self.modules[head[0]], self.goals[number]
        request = Request(goal, self._instance(head), self.hinted[level][1] if hinted else None, self.agree)
        del self.witnesses[level:]
        assert module.manifest.witness is not None
        source = iter(loaders.resolve(module.manifest.witness)(request))
        self.witnesses.append((source, request, None))
        return self._step(level, first, lambda: next(source))

    def _next(self, words: memoryview) -> int:
        level, first, answered = words
        source, _, answers = self.witnesses[level]
        if not answered:
            return self._step(level, first, lambda: next(source))
        send = getattr(source, "send", None)
        if send is None:
            raise TypeError("a querying witness must support response delivery")
        return self._step(level, first, lambda: send(answers if answered == 1 else None))

    def _step(self, level: int, first: int, advance: Callable[[], Any]) -> int:
        """Takes the witness a step further and notes the goals it suggests from number ``first`` on."""
        del self.goals[first:], self.messages[first:]
        try:
            candidate = advance()
        except StopIteration:
            return _ENDED
        source, request, _ = self.witnesses[level]
        if isinstance(candidate, Need):
            self.witnesses[level] = (source, request, _checked_need(candidate))
            return _ASKED
        if isinstance(candidate, Progress):
            return _PROGRESSED
        goals = (*_checked(candidate, request).inputs, *candidate.slots)
        self.goals += goals
        self.messages += [None] * len(goals)
        words = [word for goal in goals
                 for word in (len(goal.examples), self.key(goal), len(goal.required), *sorted(goal.required))]
        if words:
            self.reply[:len(words)] = array("q", words)
        return _SUGGESTED

    def _answer(self, words: memoryview) -> int:
        level, number = words
        source, request, need = self.witnesses[level]
        assert self.queries is not None
        answers = self.queries.ask(need, self.goals[number])
        self.witnesses[level] = (source, request, answers)
        return answers is not None

    def _leave(self, words: memoryview) -> int:
        del self.witnesses[words[0]:]
        return 0

    def _fall_back(self, words: memoryview) -> int:
        number, fuel = words
        goal = self.goals[number]
        plan = self.fallback(goal, fuel)
        if plan is None:
            return 0
        self.plans.append(plan)
        fits = infer(self.modules, goal.contract.inputs, plan) == goal.contract.output
        used = sorted(uses(plan, goal.contract.inputs)) if fits else []
        self.reply[:2 + len(used)] = array("q", [fits, len(used), *used])
        return 1


def propose(modules: Sequence[Module], target: Specification, *, types: Sequence[TypeId],
            depth: int, expansions: int, execution_budget: int,
            fallback: Callable[[Specification, int], Plan | None],
            hints: Callable[[Module, Contract, Specification], Iterable[tuple[tuple[Any, ...], ...]]] | None = None,
            stats: SearchStats | None = None,
            queries: QuerySession | None = None,
            charge: Callable[[], bool] | None = None,
            agree: Callable[[Any, Any], bool] = lambda left, right: bool(left == right)) -> Plan | None:
    """Search witness subgoals, then use a caller-supplied enumeration fallback.

    The bounds limit recursive goal visits, grounded expert instances, witness
    suggestions and per-example execution, not work inside a witness, hint
    provider, or fallback; those callbacks must enforce their own limits.
    Memoization assumes fixed, deterministic callbacks.
    The search and its memo run natively (``nca/native/searches``); Python
    runs the caller's experts, witnesses and callbacks when it asks. Goals may
    nest ``MOST_NESTED`` deep, and more raise ``RecursionError``.
    Every returned route is type-checked and checked on the goal's examples;
    this is proposal search and never a fresh-case certificate.
    """
    if any(type(n) is not int or n < 1 for n in (depth, expansions, execution_budget)):
        raise ValueError("search budgets must be positive integers")
    universe = tuple(dict.fromkeys(types))
    if not universe or any(canonical_type(typ) != typ or type_variables(parse_type(typ)) for typ in universe):
        raise ValueError("type universe must contain canonical ground types")
    if any(module.manifest.effects != frozenset() for module in modules):
        raise ValueError("witness search requires experts declaring pure effects")
    if queries is not None:
        queries.bind(target)
    stats = stats if stats is not None else SearchStats()
    if stats.expansions or stats.evaluations:
        raise ValueError("search statistics must be fresh")
    kernel = native.load("searches")
    if kernel is None:
        from nca.learning.references import witness as reference
        return reference.propose(modules, target, universe=universe, depth=depth, expansions=expansions,
                                 execution_budget=execution_budget, fallback=fallback, hints=hints, stats=stats,
                                 queries=queries, charge=charge, agree=agree)
    library = _read_experts(
        "\n".join([contract_text(module.manifest.contract) for module in modules]),
        bytes([0 if module.manifest.witness is None else 2 if module.manifest.witness_queries else 1 for module in modules]),
        "\n".join(universe))
    caller = _Caller(kernel, modules, target, execution_budget, fallback, hints, queries, charge, agree)
    caller.reply = array("q", bytes(8 * kernel.reply_room(library, len(target.contract.inputs))))
    nested = min(depth, MOST_NESTED)
    counts = stats._shared([module.manifest.ref for module in modules], nested)
    try:
        route = kernel.propose(library, contract_text(target.contract).encode(), array("q", sorted(target.required)),
                               len(target.examples), caller.key(target), min(depth, _MOST), min(expansions, _MOST), nested,
                               hints is not None, charge is not None, queries is not None, caller.reply, counts,
                               caller.name, caller.ask)
    except kernel.ProposalError as error:
        if error.variant == "Nested":
            raise RecursionError(f"witnesses' goals nest more than {MOST_NESTED} deep") from None
        raise
    finally:
        counts[2] = 0
    return caller.plan(route, target.contract.inputs) if route else None
