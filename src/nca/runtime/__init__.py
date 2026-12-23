"""Plan execution under an explicit invocation budget, with kernel-mediated requests.

A module may return a ``Request`` instead of its output. The runtime then asks
the resolver (the kernel) for a plan producing the requested type from the
request's inputs, with every module of the current request chain excluded,
executes it under the same budget, and uses its result as the requester's
output. Modules never invoke one another; every invocation is planned,
type-checked, budgeted, and recorded by the kernel (``lean/NCA/Execution/Request.lean``).

Requests are resolved lazily. A consumer module may declare
``relevant(index, provisional) -> bool``: given the provisional values of all
its inputs, whether input ``index`` can influence its result. A pending request
the consumer declares irrelevant is settled with the requester's provisional
answer instead of being resolved (``NCA.gated_error_le``,
``NCA.gated_error_eq_of_sound``). Requests whose value is consumed without a
relevance declaration, mapped, or returned are always resolved.

Evaluation is demand-driven. A consumer may declare ``demand(index, demand)``:
given the demand on its own output, what it reads of input ``index``. Inputs
(and map elements) with empty demand are not evaluated at all, so neither the
modules computing them nor requests raised there run. For demand-sound
declarations the answer is unchanged (``lean/NCA/Execution/Demand.lean``), which makes
skipping their requests a sound gate.

A module may also continue with a sub-result: ``invoke`` returns a generator
that yields ``Request`` objects of any type and receives each resolved value
before continuing, until it returns its output. Each such request is resolved
at once, with the requester in the chain (``lean/NCA/Execution/Continuation.lean``:
correct answers give correct results, and the number of requests is bounded by
the program's question depth).

A higher-order expert (§20) receives its slot fillings first, before its
inputs, each as a ``Filling``: calling it runs the slot's plan through the
kernel on the given values, bound by position, so inputs of equal type stay
apart, under the same budget, recorded in the
workspace. A call may pass the demand on its result; with empty demand the
plan is not run. ``Filling.outer`` is the demand on the expert's own output,
so an expert that knows how its output relates to its calls (``map``) can
pass demand through.

With ``cost_budget`` every invocation is also paid its declared cost before
it runs, and requests are served from what remains (``NCA.serve``): every
answer is fully paid for (``NCA.serve_spent``), and with a kernel that lets
an expert ask its own question again (``Kernel(recursive=True)``),
recursion terminates because the budget decreases. ``attempt`` reports a
refusal for lack of budget as no answer instead of an exception
(``NCA.serve_sound``: a refusal is never a wrong answer).

With a ``ResultCache``, an application of an expert that declares itself
pure, has a content identity and takes no slots is looked up by its identity
and the digests of its inputs before it runs (THEORY §28.5,
``NCA.cache_lookup_correct``). A hit is not an invocation and charges no
budget: the result was paid for when it was computed. A hit the cache
samples for a purity check is invoked and charged as usual, and its fresh
output is used (§32.3). Only results the expert returned directly are
stored; one that raised requests depends on how the kernel resolved them,
not only on the inputs.

With a ``RiskLedger`` (§33), every relevant invocation's reported risk is
added to the ledger. Relevance follows the decision demand, propagated from
the answer through each expert's ``decides`` rule (or its ``demand`` rule)
alongside the read demand: an invocation no decision depends on adds
nothing (§31.6). An expert reports through ``risk(output, *inputs)`` (``None`` for
no report), one the ledger's ``exact`` predicate accepts adds nothing, and
any other is recorded as uncertified. An expert with ``accounts_inside`` (a package's export) runs
its own route on the same ledger, which ``execute`` makes the current one
for nested executions, so it adds nothing itself and is never served from
the cache while a ledger is kept.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from math import isfinite
from typing import Any, Mapping, Protocol

from nca import native
from nca.abi import Demand, Manifest, Message, Module, Request, TypeId
from nca.cache import ResultCache, value_digest
from nca.planner import Plan
from nca.workspace import Workspace
from nca.runtime.ledger import (
    _never as _never,
    Invocation as Invocation,
    RiskLedger as RiskLedger,
    _LEDGER as _LEDGER,
    charge as charge,
)


@dataclass(frozen=True, init=False)
class InlineExpert:
    """A typed, pure route executed within its caller's runtime context.

    This representation supplies no certificate; admission remains a separate
    operation. Member implementations must remain immutable after construction.
    """

    def __init__(self, manifest: Manifest, route: Plan, *, identity: str | None = None) -> None:
        from nca.planner import Apply, Map
        from nca.router import infer

        if manifest.contract.variables or manifest.contract.slots or manifest.effects != frozenset():
            raise ValueError("an inline expert needs a ground, pure, slot-free contract")
        modules: list[Module] = []

        def visit(node: Plan) -> None:
            if isinstance(node, Apply):
                if node.module.manifest.effects != frozenset():
                    raise ValueError("inline route members must declare pure effects")
                modules.append(node.module)
                for child in (*node.args, *node.slots):
                    visit(child)
            elif isinstance(node, Map):
                visit(node.source)
                visit(node.body)

        visit(route)
        if infer(modules, manifest.contract.inputs, route) != manifest.contract.output:
            raise ValueError("inline route does not implement its contract")
        object.__setattr__(self, "manifest", manifest)
        object.__setattr__(self, "route", route)
        object.__setattr__(self, "identity", identity)

    manifest: Manifest
    route: Plan
    identity: str | None

    def invoke(self, *inputs: Any) -> Any:
        raise RuntimeError("inline experts must be invoked by the runtime")


class BudgetExceeded(RuntimeError):
    pass


class UnresolvedRequest(RuntimeError):
    pass


class Resolver(Protocol):
    def resolve(self, request: Request, chain: tuple[str, ...]) -> Plan | None: ...


@dataclass(frozen=True)
class Pending:
    """A request awaiting a decision: resolve it, or settle it provisionally."""

    request: Request
    module_id: str
    ref: str
    output: TypeId
    parents: tuple[str, ...]
    chain: tuple[str, ...]
    effects: frozenset[str] | None


def result_key(cache: ResultCache | None, ledger: RiskLedger | None, module: Module,
               values: Sequence[Any]) -> tuple[Any, ...] | None:
    """The cache key of ``module``'s invocation on ``values``, or ``None`` if
    it is not cached. A disabled cache does not inspect expert metadata."""
    if cache is None:
        return None
    binding = getattr(module, "identity", None)
    identity = getattr(module, "cache_identity", binding)
    if ledger is not None and getattr(module, "accounts_inside", False):
        return None
    if identity is None or module.manifest.effects != frozenset():
        return None
    if binding in cache.refuted:
        return None
    digests = tuple(value_digest(value) for value in values)
    return None if None in digests else (identity, digests)


class Filling:
    """A slot's plan as a function of the slot's inputs, run by the kernel."""

    def __init__(self, call: Callable[[tuple[Any, ...], Demand], Any], outer: Demand,
                 spend: Callable[[], None] | None = None) -> None:
        self._call = call
        self._spend = spend
        self.outer = outer
        """The demand on the output of the expert receiving this filling."""

    def __call__(self, *values: Any, demand: Demand = None) -> Any:
        return self._call(values, demand)

    def spend(self) -> None:
        """Charge one unit for an expert-controlled iteration or traversal step."""
        if self._spend is None:
            raise RuntimeError("slot has no runtime budget")
        self._spend()


def execute(
    plan: Plan,
    inputs: Mapping[TypeId, Message] | Sequence[Message],
    workspace: Workspace,
    budget: int,
    resolver: Resolver | None = None,
    cost_budget: float | None = None,
    cache: ResultCache | None = None,
    ledger: RiskLedger | None = None,
) -> Message:
    """Run ``plan``; each module invocation, including each element of a
    ``Map``, costs one budget unit, and with ``cost_budget`` also its
    declared cost. ``inputs`` are the available messages, in order (a mapping
    is read in its order), so several may share a type.

    On failure the workspace is rolled back to its state before execution.
    """
    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 0:
        raise ValueError("budget must be a nonnegative integer")
    if cost_budget is not None and (not isfinite(cost_budget) or cost_budget < 0):
        raise ValueError("cost_budget must be finite and nonnegative")
    given = tuple(inputs.values()) if isinstance(inputs, Mapping) else tuple(inputs)
    ledger = ledger if ledger is not None else _LEDGER.get()
    snapshot = workspace.snapshot()
    token = _LEDGER.set(ledger)
    try:
        for message in given:
            workspace.post(message)
        return run_plan(plan, given, workspace, budget, resolver, cost_budget, cache, ledger)
    except Exception:
        workspace.rollback(snapshot)
        raise
    finally:
        _LEDGER.reset(token)


def attempt(
    plan: Plan,
    inputs: Mapping[TypeId, Message] | Sequence[Message],
    workspace: Workspace,
    budget: int,
    resolver: Resolver | None = None,
    cost_budget: float | None = None,
    cache: ResultCache | None = None,
) -> Message | None:
    """``execute``, with a refusal for lack of budget reported as no answer."""
    try:
        return execute(plan, inputs, workspace, budget, resolver, cost_budget, cache)
    except BudgetExceeded:
        return None


if native.load("execution") is not None:
    from nca.runtime.executing import run_plan
else:
    from nca.runtime.reference import run_plan
from nca.runtime.process import Process as Process
