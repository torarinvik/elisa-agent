"""Running a plan in plain Python: what tests hold the native runner to, and what ``NCA_NATIVE=0`` uses."""

from __future__ import annotations

from collections.abc import Generator, Sequence
from typing import Any

from nca.abi import NOTHING, Demand, Message, Module, Request, SequenceDemand, TypeId
from nca.cache import ResultCache
from nca.effects import check_effects, effect_call, expert_scope
from nca.planner import Given, Map, Plan, output_type
from nca.runtime import BudgetExceeded, Filling, InlineExpert, Pending, Resolver, UnresolvedRequest, result_key
from nca.runtime.ledger import RiskLedger, charge
from nca.workspace import Workspace


def run_plan(plan: Plan, given: tuple[Message, ...], workspace: Workspace, budget: int, resolver: Resolver | None,
             cost_budget: float | None, cache: ResultCache | None, ledger: RiskLedger | None) -> Message:
    """The plan's answer from messages that the workspace holds already."""
    remaining = budget
    funds = cost_budget

    def spend() -> None:
        nonlocal remaining
        if remaining == 0:
            raise BudgetExceeded(f"budget of {budget} invocations exhausted")
        remaining -= 1

    def unread(node: Plan) -> Message:
        message = Message(output_type(node), None, "kernel.unread")
        workspace.post(message)
        return message

    def filling(node: Plan, inputs: tuple[TypeId, ...], ref: str, chain: tuple[str, ...],
                outer: Demand) -> Filling:
        def call(values: tuple[Any, ...], demand: Demand) -> Any:
            if demand == NOTHING:
                return unread(node).payload
            env = [Message(type_id, value, ref) for type_id, value in zip(inputs, values,
                                                                          strict=True)]
            for message in env:
                workspace.post(message)
            return force(run(node, env, chain, demand)).payload

        return Filling(call, outer, spend)

    def run(node: Plan, env: Sequence[Message], chain: tuple[str, ...],
            demand: Demand = None, decision: Demand = None) -> Message:
        nonlocal remaining, funds
        if isinstance(node, Given):
            if (node.position is not None and node.position < len(env)
                    and env[node.position].type_id == node.type_id):
                return env[node.position]
            return next(m for m in env if m.type_id == node.type_id)
        if isinstance(node, Map):
            source = force(run(node.source, env, chain))
            results = []
            length = len(source.payload)
            for i, value in enumerate(source.payload):
                element = Message(node.element, value, "map", (source.message_id,))
                workspace.post(element)
                element_demand = (demand.element(i, length)
                                  if isinstance(demand, SequenceDemand) else demand)
                element_decision = (decision.element(i, length)
                                    if isinstance(decision, SequenceDemand) else decision)
                if element_demand == NOTHING:
                    results.append(unread(node.body))
                else:
                    results.append(force(run(node.body, (element,), chain, element_demand,
                                             element_decision)))
            result = Message(
                type_id=output_type(node),
                payload=[r.payload for r in results],
                producer="map",
                parents=(source.message_id, *(r.message_id for r in results)),
            )
            workspace.post(result)
            return result
        check_effects(node.module.manifest.effects)
        declare = getattr(node.module, "demand", None)
        decides = getattr(node.module, "decides", None) or declare
        args = []
        for i, arg in enumerate(node.args):
            arg_demand = (effect_call(node.module.manifest.effects, declare, i, demand)
                          if declare is not None else None)
            arg_decision = (effect_call(node.module.manifest.effects, decides, i, decision)
                            if decides is not None else None)
            args.append(unread(arg) if arg_demand == NOTHING
                        else run(arg, env, chain, arg_demand, arg_decision))
        relevant = getattr(node.module, "relevant", None)
        provisional = ([a.payload.request.provisional if isinstance(a.payload, Pending)
                        else a.payload for a in args] if relevant is not None else None)
        for index, arg in enumerate(args):
            if not isinstance(arg.payload, Pending):
                continue
            if (relevant is not None and arg.payload.request.provisional is not None
                    and not effect_call(node.module.manifest.effects, relevant, index, provisional)):
                args[index] = settle(arg.payload)
            else:
                args[index] = force(arg)
        manifest = node.module.manifest
        contract = node.contract
        if isinstance(node.module, InlineExpert):
            return run(node.module.route, args, chain, demand, decision)
        parents = tuple(a.message_id for a in args)
        key = cache_key(node, args)
        checking = False
        if key is not None:
            hit, stored = cache.lookup(key)
            if hit and not cache.sample():
                if ledger is not None:
                    account(node.module, stored, decision, args)
                result = Message(contract.output, stored, f"{manifest.ref}+cache", parents)
                workspace.post(result)
                return result
            checking = hit
        if funds is not None:
            if manifest.cost > funds:
                raise BudgetExceeded(f"cost budget of {cost_budget} exhausted")
            funds -= manifest.cost
        spend()
        workspace.spent += manifest.cost
        fillings = [filling(sub, inputs, manifest.ref, chain, demand)
                    for sub, (inputs, _) in zip(node.slots, contract.slots, strict=True)]
        payload = effect_call(manifest.effects, node.module.invoke,
                              *fillings, *(a.payload for a in args))
        if key is not None and not isinstance(payload, (Generator, Request)):
            if checking:
                cache.check(key, stored, payload)
            else:
                cache.store(key, payload)
        if isinstance(payload, Generator):
            payload = resume(payload, manifest.module_id, manifest.ref, parents, chain,
                             manifest.effects)
        if isinstance(payload, Request):
            output = contract.output
            if payload.type_id != output:
                raise UnresolvedRequest(
                    f"{manifest.ref} requested {payload.type_id}, not its output {output}")
            pending = Pending(payload, manifest.module_id, manifest.ref, output, parents, chain,
                              manifest.effects)
            return Message(output, pending, manifest.ref, parents)
        if ledger is not None:
            account(node.module, payload, decision, args)
        result = Message(contract.output, payload, manifest.ref, parents)
        workspace.post(result)
        return result

    def account(module: Module, payload: Any, decision: Demand,
                args: Sequence[Message]) -> None:
        charge(ledger, module, payload, decision, [a.payload for a in args])

    def cache_key(node: Plan, args: Sequence[Message]) -> tuple[Any, ...] | None:
        return None if cache is None or node.slots else result_key(cache, ledger, node.module,
                                                  [a.payload for a in args])

    def resume(program: Generator[Request, object, object], module_id: str, ref: str,
               parents: tuple[str, ...], chain: tuple[str, ...],
               effects: frozenset[str] | None) -> object:
        answer = None
        try:
            while True:
                request = effect_call(effects, program.send, answer)
                answer = delegate(request, module_id, ref, request.type_id, parents,
                                  chain, effects).payload
        except StopIteration as done:
            return done.value
        finally:
            effect_call(effects, program.close)

    def settle(pending: Pending) -> Message:
        record = Message("kernel.skipped", pending.request, pending.ref, pending.parents)
        workspace.post(record)
        result = Message(pending.output, pending.request.provisional, pending.ref,
                         (record.message_id,))
        workspace.post(result)
        return result

    def force(message: Message) -> Message:
        if not isinstance(message.payload, Pending):
            return message
        pending = message.payload
        return delegate(pending.request, pending.module_id, pending.ref, pending.output,
                        pending.parents, pending.chain, pending.effects)

    def delegate(request: Request, module_id: str, ref: str, output: TypeId,
                 parents: tuple[str, ...], chain: tuple[str, ...],
                 effects: frozenset[str] | None) -> Message:
        with expert_scope(effects):
            return serve_request(request, module_id, ref, output, parents, chain)

    def serve_request(request: Request, module_id: str, ref: str, output: TypeId,
                      parents: tuple[str, ...], chain: tuple[str, ...]) -> Message:
        chain = (*chain, module_id)
        sub_plan = None if resolver is None else resolver.resolve(request, chain)
        if sub_plan is None:
            raise UnresolvedRequest(f"no route for {request.type_id} requested by {ref}")
        record = Message("kernel.request", request, ref, parents)
        workspace.post(record)
        env = [Message(type_id, value, ref, (record.message_id,))
               for type_id, value in request.inputs]
        for message in env:
            workspace.post(message)
        answer = force(run(sub_plan, env, chain))
        result = Message(output, answer.payload, f"{ref}+kernel", (answer.message_id,))
        workspace.post(result)
        return result

    return force(run(plan, given, ()))
