"""Compiled routes: a plan over many inputs at once (THEORY §34).

The kernel evaluates each node for all rows together, and a ``Map``'s body once
on the elements of all rows' sequences. An expert with
``invoke_batch(*columns) -> list`` is called once per column; others are
invoked per row. Demand is honored as by the runtime: a row whose demand on an
argument is empty passes ``None`` without evaluating it.

With a ``ResultCache``, inputs that a batch has more than once are looked up,
checked and evaluated once. With one ``RiskLedger`` per row, each row is
charged as ``execute`` charges it alone (§34.3), and an expert that accounts
inside is invoked per row with that row's ledger current.

Compilation spends no budget, records no messages and resolves no requests:
slots are refused when compiling, and a request or continuation returned at
run time raises ``NotCompilable``, after which the caller can use
``runtime.execute``, the reference semantics.
"""

from __future__ import annotations

from array import array
from collections.abc import Callable, Generator, Sequence
from functools import partial
from typing import Any, NoReturn

from nca import native
from nca.abi import NOTHING, Demand, Module, Request, SequenceDemand, TypeId
from nca.cache import ResultCache
from nca.effects import check_effects, effect_call
from nca.planner import Plan
from nca.runtime import _LEDGER, RiskLedger, charge, result_key
from nca.runtime.columns import columns_of


class NotCompilable(ValueError):
    """The route, or one of its invocations, needs the runtime."""


Row = tuple[Any, ...]
_UNKNOWN, _USED, _CHECKED = 0, 1, 2


def _admitted(module: Module) -> bool:
    """Admit an expert, and say whether it declares what it reads."""
    check_effects(module.manifest.effects)
    return getattr(module, "demand", None) is not None or getattr(module, "decides", None) is not None


def _asked(module: Module, inputs: Row, ledger: RiskLedger | None) -> Any:
    if ledger is None or not getattr(module, "accounts_inside", False):
        return effect_call(module.manifest.effects, module.invoke, *inputs)
    token = _LEDGER.set(ledger)
    try:
        return effect_call(module.manifest.effects, module.invoke, *inputs)
    finally:
        _LEDGER.reset(token)


def _together(module: Module, columns: tuple[list[Any], ...], ledgers: list[RiskLedger] | None) -> list[Any] | None:
    batch = getattr(module, "invoke_batch", None)
    if batch is None or not columns or (ledgers is not None and getattr(module, "accounts_inside", False)):
        return None
    outputs = effect_call(module.manifest.effects, lambda: list(batch(*columns)))
    if len(outputs) != len(columns[0]):
        raise ValueError(f"{module.manifest.ref} gave {len(outputs)} outputs for {len(columns[0])} rows")
    return outputs


def _wanted(module: Module, place: int, read: Demand, matters: Demand) -> tuple[Demand, Demand]:
    """What the expert reads of an argument, and what of that its decision depends on."""
    declare = getattr(module, "demand", None)
    decides = getattr(module, "decides", None) or declare
    effects = module.manifest.effects
    return (None if declare is None else effect_call(effects, declare, place, read),
            None if decides is None else effect_call(effects, decides, place, matters))


def _element(demand: Demand, place: int, length: int) -> Demand:
    return demand.element(place, length) if isinstance(demand, SequenceDemand) else demand


def _known(cache: ResultCache, key: Any) -> tuple[int, Any]:
    hit, stored = cache.lookup(key)
    return (_CHECKED if cache.sample() else _USED, stored) if hit else (_UNKNOWN, None)


def _keep(cache: ResultCache, key: Any, output: Any, known: list[Any]) -> None:
    if known:
        cache.check(key, known[0], output)
    else:
        cache.store(key, output)


def _key(cache: ResultCache, module: Module, inputs: Row, ledgers: list[RiskLedger] | None) -> Any:
    return result_key(cache, ledgers[0] if ledgers else None, module, inputs)


def _refuse(module: Module) -> NoReturn:
    raise NotCompilable(f"{module.manifest.ref} needs the kernel")


def compile_route(plan: Plan, available: Sequence[TypeId], demand: Demand = None
                  ) -> Callable[..., list[Any]]:
    """Compile ``plan`` over inputs of the ``available`` types, in order.

    The result maps a batch of rows, each one value per available type, to the
    answers ``execute`` gives for each row alone, when every expert is
    functional and its ``invoke_batch``, if any, agrees with ``invoke``. It
    takes an optional ``cache`` and an optional list of ``ledgers``, one per
    row, used as ``execute`` uses them.
    """
    kernel, columns = native.required("compiled"), columns_of(plan)
    if max(columns.inside, default=-1) >= 0:
        raise NotCompilable("inline experts require the ordinary runtime")
    if columns.slots:
        node: Any = columns.plans[min(columns.slots)]
        raise NotCompilable(f"{node.module.manifest.ref} has slots")
    types = array("q", map(columns.kind, available))

    def run(rows: Sequence[Row], cache: ResultCache | None = None,
            ledgers: Sequence[RiskLedger] | None = None) -> list[Any]:
        if ledgers is not None and len(ledgers) != len(rows):
            raise ValueError(f"expected {len(rows)} ledgers, got {len(ledgers)}")
        if wrong := {len(row) for row in rows} - {len(types)}:
            raise ValueError(f"expected {len(types)} inputs per row, got {min(wrong)}")
        caller = (_admitted, _asked, _together, _wanted, _element, partial(_key, cache), partial(_known, cache),
                  partial(_keep, cache), charge, _refuse, NOTHING, (Generator, Request), None)
        answers = kernel.answer_cases(
            caller, columns.nodes, columns.links, columns.root, columns.modules, types,
            [None, *(value for row in rows for value in row)], len(rows), demand, cache is not None,
            None if ledgers is None else list(ledgers))
        if len(answers) != len(rows):
            raise ValueError("the route reads a type that is not available")
        return answers

    return run
