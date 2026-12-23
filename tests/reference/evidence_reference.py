"""Judgements of evidence in plain Python, for comparison with the native ones."""

from __future__ import annotations

import random
from collections import Counter
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from math import fsum, isclose, isfinite
from typing import Any

from nca.abi import Message, Module, TypeId
from nca.cache import ResultCache, value_digest
from nca.compile import compile_route
from nca.evidence import Issuers, Promotion, _outcomes
from nca.evidence.alternatives import Choice, _forks, _substitute
from nca.evidence.redundancy import Vote
from nca.evidence.verification import verified_bound
from nca.objects import Ref, Store
from nca.planner import Given, Plan
from nca.router import sign_test
from nca.runtime import BudgetExceeded, Invocation, Resolver, RiskLedger, UnresolvedRequest, execute
from nca.stats import clopper_pearson_upper, family_audit_alpha
from nca.workspace import Workspace


def promote(modules: Sequence[Module], store: Store, bench: Ref, issuers: Issuers,
            alpha: float = 0.05) -> tuple[list[Module], list[Promotion]]:
    library = list(modules)
    promotions: list[Promotion] = []
    decided = set()
    for i, incumbent in enumerate(library):
        contract = incumbent.manifest.contract
        if contract in decided:
            continue
        decided.add(contract)
        base = _outcomes(incumbent, store, bench, issuers)
        if base is None:
            continue
        challengers = [(j, m, found) for j, m in enumerate(library[i + 1:], i + 1)
                       if m.manifest.contract == contract
                       and (found := _outcomes(m, store, bench, issuers)) is not None]
        if any(len(found) != len(base) for _, _, found in challengers):
            raise ValueError(f"evaluations on {bench} have different lengths")
        if not challengers:
            continue
        best = _supported(base, [found for _, _, found in challengers], alpha)
        if best is None:
            continue
        chosen, p_value, level = best
        j, challenger, found = challengers[chosen]
        promotions.append(_promotion(incumbent, challenger, base, found, p_value, level))
        library[i], library[j] = library[j], library[i]
    return library, promotions


def _supported(base: Sequence[bool], challengers: Sequence[Sequence[bool]],
               alpha: float) -> tuple[int, float, float] | None:
    level = family_audit_alpha(alpha, len(challengers))
    tests = [sign_test(base, found, level) for found in challengers]
    supported = [(p_value, place) for place, (accepted, p_value) in enumerate(tests) if accepted]
    if not supported:
        return None
    p_value, place = min(supported)
    return place, p_value, level


def _promotion(incumbent: Module, challenger: Module, base: Sequence[bool],
               found: Sequence[bool], p_value: float, level: float) -> Promotion:
    return Promotion(incumbent, challenger, sum(c and not o for o, c in zip(base, found)),
                     sum(o and not c for o, c in zip(base, found)), p_value, level)


def hotspots(ledgers: Sequence[RiskLedger]) -> list[tuple[Module, float]]:
    totals: dict[int, list[Any]] = {}
    for ledger in ledgers:
        for module, _, report in ledger.entries:
            totals.setdefault(id(module), [module, 0.0])[1] += report
    return sorted(((m, t) for m, t in totals.values()), key=lambda entry: -entry[1])


def sample_invocations(ledgers: Sequence[RiskLedger], rate: float, seed: int = 0,
                       select: Callable[[Module], bool] | None = None) -> list[Invocation]:
    if not 0.0 <= rate <= 1.0:
        raise ValueError("the sampling rate must be a probability")
    coins = random.Random(seed)
    return [invocation for ledger in ledgers for invocation in ledger.invocations
            if (select is None or select(invocation.expert)) and coins.random() < rate]


def _charge(ledger: RiskLedger) -> float:
    return min(1.0, ledger.charge) if ledger.certified else 1.0


def answer_over_alternatives(plan: Plan, available: Sequence[TypeId],
                             rows: Sequence[tuple[Any, ...]], delta: float,
                             exact: Callable[[Module], bool] | None = None,
                             cache: ResultCache | None = None) -> list[Choice]:
    forks = list(_forks(plan))
    if len(forks) != 1:
        raise ValueError(f"the route needs exactly one fork outside map bodies, has {len(forks)}")
    (fork,) = forks

    def ledgers(n: int) -> list[RiskLedger]:
        return [RiskLedger() if exact is None else RiskLedger(exact) for _ in range(n)]

    before = ledgers(len(rows))
    inputs = [compile_route(arg, available)(rows, cache=cache, ledgers=before)
              for arg in fork.args]
    expanded: list[tuple[Any, ...]] = []
    weights: list[tuple[int, float]] = []
    for j, row in enumerate(rows):
        for output, q in fork.module.candidates(*(column[j] for column in inputs)):
            expanded.append((*row, output))
            weights.append((j, q))
    after = ledgers(len(expanded))
    rest = _substitute(plan, fork, Given(fork.contract.output, len(available)))
    answers = (compile_route(rest, (*available, fork.contract.output))(
        expanded, cache=cache, ledgers=after) if expanded else [])
    support: list[dict[Any, tuple[float, Any]]] = [{} for _ in rows]
    for (j, q), answer, ledger in zip(weights, answers, after, strict=True):
        key = value_digest(answer)
        total, _ = support[j].get(key, (0.0, answer))
        support[j][key] = (total + q * (1.0 - _charge(ledger)), answer)
    choices = []
    for j, ledger in enumerate(before):
        best, answer = max(support[j].values(), key=lambda entry: entry[0],
                           default=(0.0, None))
        bound = min(1.0, _charge(ledger) + 1.0 - best)
        count = sum(1 for k, _ in weights if k == j)
        choices.append(Choice(answer if bound <= delta else None, bound, count))
    return choices


def fit_table(module: Module, values: Sequence[Any], labels: Sequence[Any],
              correct: Callable[[Any, Any], bool], stratum: Callable[..., Hashable],
              beta: float, ranks: int) -> dict[tuple[Hashable, int], float]:
    counts: dict[tuple[Hashable, int], list[int]] = {}
    strata: dict[Hashable, int] = {}
    for value, label in zip(values, labels, strict=True):
        outputs = list(module.alternatives(value))
        key = stratum(value)
        strata[key] = strata.get(key, 0) + 1
        for k in range(ranks):
            cell = counts.setdefault((key, k), [0, 0])
            if k < len(outputs) and correct(outputs[k], label):
                cell[0] += 1
    for (key, _), cell in counts.items():
        cell[1] = strata[key]
    level = beta / max(len(counts), 1)
    return {cell: 1.0 - clopper_pearson_upper(n - s, n, level)
            for cell, (s, n) in counts.items()}


def vote(routes: Sequence[Plan], inputs: Mapping[TypeId, Message] | Sequence[Message],
         budget: int, resolver: Resolver | None = None) -> Vote:
    tallies: list[tuple[Any, str | None, int]] = []
    for route in routes:
        try:
            value = execute(route, inputs, Workspace(), budget, resolver).payload
        except (BudgetExceeded, UnresolvedRequest):
            continue
        digest = value_digest(value)
        for position, (seen, key, votes) in enumerate(tallies):
            if (key == digest) if digest is not None and key is not None else seen == value:
                tallies[position] = (seen, key, votes + 1)
                break
        else:
            tallies.append((value, digest, 1))
    best = max(tallies, key=lambda entry: entry[2], default=(None, None, 0))
    winner = 2 * best[2] > len(routes)
    return Vote(best[0] if winner else None, best[2] if winner else 0, len(routes))


def answer_verified(plan: Plan, available: Sequence[TypeId], rows: Sequence[tuple[Any, ...]],
                    delta: float, verify: Callable[..., bool], miss: float,
                    false_reject: float, exact: Callable[[Module], bool] | None = None,
                    cache: ResultCache | None = None) -> list[Choice]:
    ledgers = [RiskLedger() if exact is None else RiskLedger(exact) for _ in rows]
    answers = compile_route(plan, available)(rows, cache=cache, ledgers=ledgers)
    choices = []
    for row, answer, ledger in zip(rows, answers, ledgers, strict=True):
        if not verify(*row, answer):
            choices.append(Choice(None, 1.0, 1))
            continue
        charge = min(1.0, ledger.charge) if ledger.certified else 1.0
        bound = verified_bound(charge, miss, false_reject)
        choices.append(Choice(answer if bound <= delta else None, bound, 1))
    return choices


def fitting(rules: Iterable[Mapping[Any, Any]], shown: Mapping[Any, Any]) -> list[Mapping[Any, Any]]:
    return [rule for rule in rules if all(rule[test] == outcome for test, outcome in shown.items())]


def splitting(rules: Sequence[Mapping[Any, Any]], tests: Iterable[Any]) -> Any:
    best: Any = None
    least = len(rules)
    for test in tests:
        largest = max(Counter(rule[test] for rule in rules).values(), default=0)
        if largest < least:
            best, least = test, largest
    return best


def expected_test_gain(
    prior: Sequence[float],
    likelihoods: Sequence[Sequence[float]],
    continuation: Callable[[tuple[float, ...]], float],
    opportunities: int,
    price: float,
) -> float:
    belief = tuple(prior)
    models = tuple(tuple(row) for row in likelihoods)

    def distribution(values: tuple[float, ...]) -> bool:
        return all(isfinite(p) and p >= 0 for p in values) and isclose(fsum(values), 1.0)

    if not distribution(belief) or len(models) != len(belief):
        raise ValueError("expected one observation distribution per prior hypothesis")
    if any(len(row) != len(models[0]) or not distribution(row) for row in models):
        raise ValueError("expected probability distributions over a common observation space")
    if opportunities < 0 or not isfinite(price) or price < 0:
        raise ValueError("expected nonnegative opportunities and a finite nonnegative price")
    if not opportunities:
        return -price

    gains = []
    before = continuation(belief)
    for likelihood in zip(*models, strict=True):
        joint = tuple(p * q for p, q in zip(belief, likelihood, strict=True))
        chance = fsum(joint)
        if chance:
            posterior = tuple(p / chance for p in joint)
            gains.append(chance * (continuation(posterior) - before))
    return opportunities * fsum(gains) - price
