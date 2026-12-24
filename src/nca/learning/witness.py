"""Typed, proposal-only witness specifications for composition search.

Witnesses are supplied by expert packages. Their suggestions are not
certificates: callers must validate candidate routes on independent cases.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Generator, Iterable, Iterator, Sequence
from dataclasses import dataclass
from functools import lru_cache, partial
from typing import Any

from nca import native
from nca.abi import Contract, Manifest, Message, Module, TypeId, canonical_type, parse_type, type_variables
from nca.held import Held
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


_END = object()
"""What ends the steps of an answer or of a witness."""
_MISMATCHED = ValueError, "query inputs must match the task scope"


class QuerySession(Held, settled=("limit",), decided=("ask_steps", "bind")):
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
        self._kernel: Any = native.required("searches")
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
        """The inputs asked and their answers, in order. A copy: adding to it changes nothing here."""
        return list(self._answers)

    def bind(self, target: Specification) -> None:
        """Fix the original task goal before nested subgoals are searched."""
        if self.target is not None and self.target is not target:
            raise ValueError("query session is bound to a different task goal")
        self.target = target

    def ask(self, need: Need, target: Specification) -> tuple[Any, ...] | None:
        """The answers to a whole batch, or ``None`` where it does not fit the limit or the goal is another."""
        if self._foreign(target):
            return None
        answers: list[Any] = []
        fits = self._kernel.ask_questions(self._account, self._values, need.inputs, len(target.contract.inputs), VALUE_KINDS,
                                          _MISMATCHED, self.oracle, self._answers, answers)
        return tuple(answers) if fits else None

    def ask_steps(self, need: Need, target: Specification) -> Generator[None, None, tuple[Any, ...] | None]:
        """Reserve a whole batch and issue at most one oracle call per step."""
        if self._foreign(target):
            return None
        kernel, account = self._kernel, self._account
        questions = array("q", kernel.question_numbers(self._values, need.inputs, len(target.contract.inputs), VALUE_KINDS, _MISMATCHED))
        if not kernel.questions_fit(account, questions):
            return None
        batch = kernel.begin_questions(account, questions)
        answers: list[Any] = []
        try:
            yield from iter(partial(kernel.ask_next_question, account, batch, need.inputs, self.oracle, self._answers, answers, (_END, None)), _END)
            return tuple(answers)
        finally:
            kernel.release_questions(account, batch)

    def _foreign(self, target: Specification) -> bool:
        """Whether the session is for another goal. One that is for none yet is for this from now on."""
        if self.target is None:
            self.target = target
        return self.target is not target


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


def _steps(manifest: Manifest, request: Request, queries: QuerySession | None, quiet: bool) -> Iterator[Any]:
    """What the kernel gives for each step of a witness until its end, with ``quiet`` only the suggestions."""
    if manifest.witness is None:
        return iter(())
    kernel = native.required("searches")
    # In the order in which the kernel reads them (`WalkingHeld` and `PassageHeld`).
    caller = manifest.contract, request, manifest.witness, loaders.resolve, queries, None
    return iter(partial(kernel.next_suggestion, kernel.walk_witness(), caller, _SUGGESTING, contract_text(manifest.contract).encode(),
                        contract_text(request.expert).encode(), quiet, [None] * 4, _END), _END)


def decomposition_steps(manifest: Manifest, request: Request,
                        queries: QuerySession | None = None) -> Iterator[Decomposition | None]:
    """Call a declared witness and reject suggestions with mismatched scopes.

    Missing witnesses yield no suggestions, allowing a search to fall back to
    enumeration. Semantic soundness of suggestions is a witness obligation;
    the function neither evaluates nor admits a resulting route.
    """
    return _steps(manifest, request, queries, False)


def decompositions(manifest: Manifest, request: Request,
                   queries: QuerySession | None = None) -> Iterator[Decomposition]:
    """Return decompositions while consuming cooperative progress events."""
    return _steps(manifest, request, queries, True)


_MOST = (1 << 63) - 1
_UNLIKE = "witness subgoals do not match the expert's contract"
# In the order in which the kernel reads them (`SuggestingHeld`).
_SUGGESTING = (Need, Progress, Decomposition, StopIteration, AttributeError,
               (TypeError, "witness must return Decomposition values"), (ValueError, _UNLIKE),
               (ValueError, "witness slots cannot require parameter positions"),
               (ValueError, "witness query must contain at least one input"),
               (TypeError, "a querying witness must support response delivery"),
               (ValueError, "expert contract is not an instance of the manifest"))


def _message(typ: TypeId, value: Any, example: int, position: int) -> Message:
    return Message(typ, value, "witness-input", message_id=f"{example}:{position}")


@lru_cache(maxsize=64)
def _universe(types: tuple[TypeId, ...]) -> str:
    """The types as the kernel reads them, each once."""
    universe = tuple(dict.fromkeys(types))
    if not universe or any(canonical_type(typ) != typ or type_variables(parse_type(typ)) for typ in universe):
        raise ValueError("type universe must contain canonical ground types")
    return "\n".join(universe)


@lru_cache(maxsize=64)
def _read_experts(contracts: str, witnesses: bytes, universe: str) -> Any:
    return native.required("searches").read_proposal_experts(contracts.encode(), witnesses, universe.encode())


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
    universe = _universe(tuple(types))
    if any(module.manifest.effects != frozenset() for module in modules):
        raise ValueError("witness search requires experts declaring pure effects")
    if queries is not None:
        queries.bind(target)
    stats = stats if stats is not None else SearchStats()
    if stats.expansions or stats.evaluations:
        raise ValueError("search statistics must be fresh")
    kernel = native.required("searches")
    library = _read_experts(
        "\n".join([contract_text(module.manifest.contract) for module in modules]),
        bytes([0 if module.manifest.witness is None else 2 if module.manifest.witness_queries else 1 for module in modules]), universe)

    def run(plan: Plan, messages: tuple[Message, ...]) -> Any:
        return execute(plan, messages, Workspace(), execution_budget).payload

    nested = min(depth, MOST_NESTED)
    counts = stats._shared([module.manifest.ref for module in modules], nested)
    found: list[Plan] = []
    # In the orders in which the kernel reads them (`ProposingHeld`, `ProposingMeans` and `MakingHeld`).
    caller = run, agree, fallback, hints, None if queries is None else queries.ask, charge
    means = _message, Request, loaders.resolve, infer, uses, _FAILURES, None
    try:
        kernel.propose(library, contract_text(target.contract).encode(), min(depth, _MOST), min(expansions, _MOST), nested, counts,
                       kernel.value_table(), VALUE_KINDS, target, tuple(modules), caller, means, (Given, Apply), _SUGGESTING, found)
    except kernel.ProposalError as error:
        if error.variant == "Nested":
            raise RecursionError(f"witnesses' goals nest more than {MOST_NESTED} deep") from None
        raise
    finally:
        counts[2] = 0
    return found[0] if found else None
