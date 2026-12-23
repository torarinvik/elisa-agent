"""What retained evidence says of proposals, in plain Python, for comparison with the native decisions."""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import replace
from typing import Any

from nca.abi import Module
from nca.evidence import Audit
from nca.objects import Ref
from nca.planner import Given, Map, Plan
from nca.planner.terms import plan_postorder
from nca.retention import _EvaluationRow
from nca.retention.signals import identity
from nca.runtime import Invocation, RiskLedger

_Baseline = dict[Ref, str] | tuple[tuple[Ref, ...], str]


def _indexed(row: _Baseline) -> dict[Ref, str]:
    return row if isinstance(row, dict) else dict(zip(*row, strict=True))


def _merge_baselines(rows: Iterable[_EvaluationRow], *, max_cases: int, columns: bool) -> dict[str, _Baseline]:
    """Keep a single attestation in column order until merging requires indexing."""
    frozen: dict[str, _Baseline] = {}
    cases = 0
    for identity, records, bits in rows:
        if identity not in frozen:
            cases += len(records)
            if cases > max_cases:
                raise ValueError("retained replay exceeds case budget")
            frozen[identity] = (records, bits) if columns and type(bits) is str else dict(zip(records, bits, strict=True))
            continue
        baseline = frozen[identity] = _indexed(frozen[identity])
        for reference, bit in zip(records, bits, strict=True):
            if reference in baseline:
                if baseline[reference] != bit:
                    raise ValueError("trusted retained outcomes disagree")
                continue
            baseline[reference] = bit
            cases += 1
            if cases > max_cases:
                raise ValueError("retained replay exceeds case budget")
    return frozen


def surprise(ledgers: Sequence[RiskLedger],
             key: Callable[[Invocation], Hashable | None] = identity, *,
             audits: Mapping[Hashable, Audit] | None = None,
             alpha: float = 0.05) -> dict[Hashable, float]:
    """Each observed key's surprise over one window; ``key`` returning ``None``
    skips an invocation. Audited keys count even without invocations."""
    if not 0 < alpha < 1:
        raise ValueError("alpha must lie in (0, 1)")
    totals: dict[Hashable, list[float]] = {}
    for ledger in ledgers:
        for invocation in ledger.invocations:
            name = key(invocation)
            if name is None:
                continue
            if not 0 <= invocation.report <= 1:
                raise ValueError("reported risks must be probabilities")
            entry = totals.setdefault(name, [0.0, 0])
            entry[0] += invocation.report
            entry[1] += 1
    signals = {name: total / count for name, (total, count) in totals.items()}
    for name, result in (audits or {}).items():
        if result.refutes(alpha):
            signals[name] = 1.0
        else:
            signals.setdefault(name, 0.0)
    return signals


def _disjoint_pairs(cases: Sequence[tuple[Any, Any]], keys: Sequence[Hashable],
                    separates: Callable[[Any, Any], bool]) -> list[tuple[int, int]]:
    """Greedy maximal matching, retaining every unmatched observation.

    For pure callbacks, no incompatible pair remains among final unmatched
    observations. This is not maximum matching. A bucket may require quadratic
    callback work; arbitrary semantic separation cannot be replaced by label
    equality or interpreted inside a numerical kernel.
    """
    pending: dict[Hashable, list[int]] = {}
    pairs: list[tuple[int, int]] = []
    for i, (_, label) in enumerate(cases):
        bucket = pending.setdefault(keys[i], [])
        position = next((p for p, j in enumerate(bucket)
                         if separates(cases[j][1], label)), None)
        if position is None:
            bucket.append(i)
        else:
            j = bucket.pop(position)
            pairs.append((j, i))
            if not bucket:
                del pending[keys[i]]
    return pairs


def _rewrite(plan: Plan, changes: Mapping[int, Module], memo: dict[int, Plan]) -> Plan:
    for node in plan_postorder(plan):
        if id(node) in memo:
            continue
        result: Plan
        if isinstance(node, Given):
            result = node
        elif isinstance(node, Map):
            source, body = memo[id(node.source)], memo[id(node.body)]
            result = (
                node
                if source is node.source and body is node.body
                else replace(node, source=source, body=body)
            )
        else:
            module = changes.get(id(node.module), node.module)
            args = tuple(memo[id(child)] for child in node.args)
            slots = tuple(memo[id(child)] for child in node.slots)
            unchanged = module is node.module and all(
                a is b for a, b in zip((*args, *slots), (*node.args, *node.slots), strict=True)
            )
            result = node if unchanged else replace(node, module=module, args=args, slots=slots)
        memo[id(node)] = result
    return memo[id(plan)]
