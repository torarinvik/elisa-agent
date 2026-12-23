"""Running a plan of Python experts, as Elisa says (``native/runtime/executing.elisa.inc``).

Elisa decides which expert is asked next, with which messages, which arguments nobody reads, which questions are
answered and for whom, and keeps the budgets. This side keeps the messages, whose numbers Elisa uses, and calls the
experts, the resolver, the cache and the ledger, which are the caller's.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Generator, Iterator
from contextlib import AbstractContextManager
from typing import Any, NamedTuple, NoReturn

from nca import native
from nca.abi import NOTHING, Demand, Manifest, Message, Module, Request, SequenceDemand
from nca.cache import ResultCache
from nca.effects import _GRANTED, check_effects, effect_call, expert_scope
from nca.planner import Plan
from nca.runtime import BudgetExceeded, Filling, Pending, Resolver, UnresolvedRequest, result_key
from nca.runtime.columns import PlanColumns, columns_of
from nca.runtime.ledger import RiskLedger, charge
from nca.workspace import Workspace

_EVERYTHING, _NOTHING = 0, 1
# What came of an invocation: a value, a question in its place, or one in its course.
_VALUE, _QUESTION, _ASKING = 0, 1, 2
_END = object()

_Answer = tuple[int, int]
_NO_ANSWER: _Answer = (0, 0)


def run_plan(plan: Plan, given: tuple[Message, ...], workspace: Workspace, budget: int, resolver: Resolver | None,
             cost_budget: float | None, cache: ResultCache | None, ledger: RiskLedger | None) -> Message:
    """The plan's answer from messages that the workspace holds already."""
    return _Run(plan, given, workspace, budget, resolver, cost_budget, cache, ledger).followed()


class _Served(NamedTuple):
    """A question being answered under its expert's effects."""

    scope: AbstractContextManager[None]
    question: Pending

    def close(self) -> None:
        self.scope.__exit__(None, None, None)


class _Program(NamedTuple):
    """A generator that goes on once its question is answered."""

    generator: Generator[Any, Any, Any]
    effects: frozenset[str] | None

    def close(self) -> None:
        effect_call(self.effects, self.generator.close)


class _Run:
    """One run's messages, demands and experts by number, and what is open: scopes and generators."""

    def __init__(self, plan: Plan, given: tuple[Message, ...], workspace: Workspace, budget: int,
                 resolver: Resolver | None, cost_budget: float | None, cache: ResultCache | None,
                 ledger: RiskLedger | None) -> None:
        self.workspace, self.budget, self.cost_budget = workspace, budget, cost_budget
        self.resolver, self.cache, self.ledger = resolver, cache, ledger
        self.messages = list(given)
        self.demands: list[Any] = [None, NOTHING]
        self.modules: list[Module] = []
        self.manifests: list[Manifest] = []
        self.parts: list[tuple[int, PlanColumns]] = []
        self.nodes = 0
        self.elements: dict[int, tuple[Iterator[Any], int]] = {}
        self.open: list[_Served | _Program] = []
        self.kept: tuple[Any, Any, bool] | None = None
        self.question: Pending | None = None
        self.native = native.required("execution")
        columns, *described = self._part(plan)
        kinds = array("q", [columns.kind(message.type_id) for message in given])
        self.kernel = self.native.open_run(*described, columns.root, kinds, min(budget, 2**63 - 1),
                                           -1.0 if cost_budget is None else float(cost_budget), cache is not None,
                                           _GRANTED.get() is not None)

    def _part(self, plan: Plan) -> tuple[PlanColumns, array[int], array[int], array[int], array[float]]:
        """A plan's columns, with what its experts declare now."""
        columns = columns_of(plan)
        experts, costs = array("q"), array("d")
        for module, manifest, inside in zip(columns.modules, columns.manifests, columns.inside):
            reads = getattr(module, "demand", None) is not None or getattr(module, "decides", None) is not None
            experts.extend((reads + 2 * (getattr(module, "relevant", None) is not None), inside))
            costs.append(manifest.cost)
        self.parts.append((self.nodes, columns))
        self.nodes += len(columns.plans)
        self.modules += columns.modules
        self.manifests += columns.manifests
        return columns, columns.nodes, columns.links, experts, costs

    def _place(self, node: int) -> tuple[PlanColumns, int]:
        """The part a node is in, and its place there."""
        first, columns = self.parts[-1]
        if node < first:
            first, columns = next(part for part in reversed(self.parts) if node >= part[0])
        return columns, node - first

    def _kind(self, node: int) -> Any:
        columns, place = self._place(node)
        return columns.kinds[place]

    def _demand(self, demand: Demand) -> int:
        if demand is None:
            return _EVERYTHING
        if demand == NOTHING:
            return _NOTHING
        self.demands.append(demand)
        return len(self.demands) - 1

    def _arrived(self, message: Message) -> None:
        self.workspace.post(message)
        self.messages.append(message)

    def followed(self) -> Message:
        """Do what Elisa says until the run, or the slot's call entered last, has its message."""
        advance, kernel, does = self.native.continue_run, self.kernel, _DOES
        opened, answer = len(self.open), _NO_ANSWER
        try:
            while True:
                action, *told = advance(kernel, *answer)
                if action == _DONE:
                    return self.messages[told[0]]
                answer = does[action](self, *told)
        except BaseException as error:
            # An expert may catch this and go on: what was looked up for the one given up is not for the next.
            self.kept = None
            try:
                while len(self.open) > opened:
                    self.open.pop().close()
            finally:
                self.native.leave_run(kernel)
            if isinstance(error, self.native.RunError):
                self._refuse(error)
            raise

    def _refuse(self, error: Any) -> NoReturn:
        match error.variant:
            case "Calls":
                raise BudgetExceeded(f"budget of {self.budget} invocations exhausted") from None
            case "Cost":
                raise BudgetExceeded(f"cost budget of {self.cost_budget} exhausted") from None
            case "Unbound":
                raise LookupError("the plan reads an input that is not there") from None
        raise error

    def spend(self) -> None:
        try:
            self.native.charge_run(self.kernel)
        except self.native.RunError as error:
            self._refuse(error)

    def check(self, expert: int) -> _Answer:
        check_effects(self.manifests[expert].effects)
        return _NO_ANSWER

    def unread(self, node: int) -> _Answer:
        self._arrived(Message(self._kind(node), None, "kernel.unread"))
        return _NO_ANSWER

    def read(self, expert: int, argument: int, demand: int, decision: int) -> _Answer:
        """What the expert reads of an argument, and what its decision rests on there."""
        module, effects = self.modules[expert], self.manifests[expert].effects
        declare = getattr(module, "demand", None)
        decides = getattr(module, "decides", None) or declare
        needed = _EVERYTHING if declare is None else self._demand(
            effect_call(effects, declare, argument, self.demands[demand]))
        return needed, _EVERYTHING if decides is None else self._demand(
            effect_call(effects, decides, argument, self.demands[decision]))

    def weigh(self, expert: int, argument: int, *given: int) -> _Answer:
        """Whether the open question among the arguments matters, given the askers' own answers."""
        payloads = [self.messages[number].payload for number in given]
        provisional = [payload.request.provisional if isinstance(payload, Pending) else payload for payload in payloads]
        matters = effect_call(self.manifests[expert].effects, self.modules[expert].relevant,  # type: ignore[attr-defined]
                              argument, provisional)
        return bool(matters), 0

    def skip(self, question: int) -> _Answer:
        pending = self.messages[question].payload
        record = Message("kernel.skipped", pending.request, pending.ref, pending.parents)
        self.workspace.post(record)
        self._arrived(Message(pending.output, pending.request.provisional, pending.ref, (record.message_id,)))
        return _NO_ANSWER

    def _account(self, expert: int, payload: Any, decision: int, args: tuple[int, ...]) -> None:
        if self.ledger is not None:
            charge(self.ledger, self.modules[expert], payload, self.demands[decision],
                   [self.messages[number].payload for number in args])

    def look(self, expert: int, node: int, decision: int, *args: int) -> _Answer:
        """Take a kept result, unless this one is to be checked against a fresh one."""
        assert self.cache is not None
        key = result_key(self.cache, self.ledger, self.modules[expert], [self.messages[number].payload for number in args])
        if key is None:
            return _NO_ANSWER
        hit, stored = self.cache.lookup(key)
        if hit and not self.cache.sample():
            self._account(expert, stored, decision, args)
            self._arrived(Message(self._kind(node), stored, f"{self.manifests[expert].ref}+cache",
                                  tuple(self.messages[number].message_id for number in args)))
            return 1, 0
        self.kept = key, stored, hit
        return _NO_ANSWER

    def invoke(self, expert: int, node: int, chain: int, demand: int, decision: int, *args: int) -> _Answer:
        manifest, given = self.manifests[expert], [self.messages[number].payload for number in args]
        kept, self.kept = self.kept, None
        self.workspace.spent += manifest.cost
        payload = effect_call(manifest.effects, self.modules[expert].invoke,
                              *self._fillings(manifest, node, chain, demand), *given)
        if isinstance(payload, Generator):
            self.open.append(_Program(payload, manifest.effects))
            return self._sent(expert, node, decision, args, None)
        if kept is not None and not isinstance(payload, Request):
            assert self.cache is not None
            key, stored, checking = kept
            if checking:
                self.cache.check(key, stored, payload)
            else:
                self.cache.store(key, payload)
        return self._replied(expert, node, decision, args, payload)

    def _fillings(self, manifest: Manifest, node: int, chain: int, demand: int) -> list[Filling]:
        columns, place = self._place(node)
        slots = columns.slots.get(place)
        if slots is None:
            return []
        links = 6 * place + 3
        first = columns.nodes[links] + columns.nodes[links + 1]
        offset = node - place
        return [self._filling(columns.links[first + slot] + offset, taken, kinds, manifest.ref, chain, self.demands[demand])
                for slot, (taken, kinds) in enumerate(slots)]

    def _filling(self, body: int, taken: tuple[Any, ...], kinds: array[int], ref: str, chain: int,
                 outer: Demand) -> Filling:
        def call(values: tuple[Any, ...], demand: Demand) -> Any:
            if demand == NOTHING:
                self.workspace.post(Message(self._kind(body), None, "kernel.unread"))
                return None
            env = [Message(type_id, value, ref) for type_id, value in zip(taken, values, strict=True)]
            for message in env:
                self.workspace.post(message)
            self.native.enter_run(self.kernel, body, kinds, chain, self._demand(demand), _GRANTED.get() is not None)
            self.messages += env
            return self.followed().payload

        return Filling(call, outer, self.spend)

    def _sent(self, expert: int, node: int, decision: int, args: tuple[int, ...], answer: Any) -> _Answer:
        """Go on with the generator opened last, up to its next question or its result."""
        program, manifest = self.open[-1], self.manifests[expert]
        assert isinstance(program, _Program)
        try:
            request = effect_call(program.effects, program.generator.send, answer)
        except StopIteration as done:
            self.open.pop().close()
            return self._replied(expert, node, decision, args, done.value)
        self.question = Pending(request, manifest.module_id, manifest.ref, request.type_id,
                                tuple(self.messages[number].message_id for number in args), (), manifest.effects)
        return _ASKING, 0

    def resume(self, expert: int, node: int, decision: int, message: int, *args: int) -> _Answer:
        return self._sent(expert, node, decision, args, self.messages[message].payload)

    def _replied(self, expert: int, node: int, decision: int, args: tuple[int, ...], payload: Any) -> _Answer:
        manifest, output = self.manifests[expert], self._kind(node)
        parents = tuple([self.messages[number].message_id for number in args])
        if isinstance(payload, Request):
            if payload.type_id != output:
                raise UnresolvedRequest(f"{manifest.ref} requested {payload.type_id}, not its output {output}")
            pending = Pending(payload, manifest.module_id, manifest.ref, output, parents, (), manifest.effects)
            self.messages.append(Message(output, pending, manifest.ref, parents))
            return _QUESTION, payload.provisional is not None
        self._account(expert, payload, decision, args)
        self._arrived(Message(output, payload, manifest.ref, parents))
        return _VALUE, 0

    def next(self, node: int, source: int, place: int, demand: int, decision: int) -> _Answer:
        """A map's next element and what is read of its result, or -1 where there is none."""
        message = self.messages[source]
        if place == 0:
            self.elements[source] = iter(message.payload), len(message.payload)
        values, length = self.elements[source]
        value = next(values, _END)
        if value is _END:
            del self.elements[source]
            return -1, 0
        columns, at = self._place(node)
        element = columns.plans[at].element  # type: ignore[union-attr]
        self._arrived(Message(element, value, "map", (message.message_id,)))
        return self._element(demand, place, length), self._element(decision, place, length)

    def _element(self, demand: int, place: int, length: int) -> int:
        whole = self.demands[demand]
        return self._demand(whole.element(place, length)) if isinstance(whole, SequenceDemand) else demand

    def collect(self, node: int, source: int, *results: int) -> _Answer:
        rows = [self.messages[number] for number in results]
        self._arrived(Message(self._kind(node), [row.payload for row in rows], "map",
                              (self.messages[source].message_id, *(row.message_id for row in rows))))
        return _NO_ANSWER

    def resolve(self, question: int, *askers: int) -> _Answer:
        """Have the resolver plan an answer to a question of the first asker, asked for the others."""
        pending = self.question if question < 0 else self.messages[question].payload
        assert isinstance(pending, Pending)
        scope = expert_scope(pending.effects)
        scope.__enter__()
        self.open.append(_Served(scope, pending))
        request, chain = pending.request, tuple([self.manifests[asker].module_id for asker in reversed(askers)])
        plan = None if self.resolver is None else self.resolver.resolve(request, chain)
        if plan is None:
            raise UnresolvedRequest(f"no route for {request.type_id} requested by {pending.ref}")
        record = Message("kernel.request", request, pending.ref, pending.parents)
        self.workspace.post(record)
        for type_id, value in request.inputs:
            self._arrived(Message(type_id, value, pending.ref, (record.message_id,)))
        columns, *described = self._part(plan)
        kinds = array("q", [columns.kind(type_id) for type_id, _ in request.inputs])
        self.native.supply_run(self.kernel, *described, columns.root, kinds, _GRANTED.get() is not None)
        return _NO_ANSWER

    def deliver(self, _: int, answer: int) -> _Answer:
        served, message = self.open.pop(), self.messages[answer]
        assert isinstance(served, _Served)
        try:
            pending = served.question
            self._arrived(Message(pending.output, message.payload, f"{pending.ref}+kernel", (message.message_id,)))
        finally:
            served.close()
        return _NO_ANSWER


# What Elisa may say, by number.
_DONE = 5
_DOES: tuple[Callable[..., _Answer], ...] = (
    _Run.check, _Run.unread, _Run.skip, _Run.collect, _Run.deliver, _Run.check, _Run.read, _Run.weigh, _Run.look,
    _Run.invoke, _Run.resume, _Run.next, _Run.resolve)
