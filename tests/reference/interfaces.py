"""Bridges, heads, companions and quotients as they were in Python, to compare the native ones with."""

import math
from collections import Counter, deque
from collections.abc import Callable, Hashable, Sequence
from dataclasses import replace
from itertools import chain, combinations, islice
from typing import Any

from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.learning.discovery import Decoded, Decoder, JointFeature, Proposal, fit_decoder
from nca.learning.interfaces import AdapterFitter, FeatureRefiner, HeadProposer
from nca.objects import Constructor, canonical, digest
from nca.value_codec import encode_value


def fit_interface_bridge(source: Module, teacher: Module, rows: Sequence[tuple[Any, ...]], *,
                         adapter_cost: float, fit: AdapterFitter = fit_decoder) -> Decoded:
    if not math.isfinite(adapter_cost) or adapter_cost < 0:
        raise ValueError("adapter cost must be finite and nonnegative")
    contract = teacher.manifest.contract
    if replace(source.manifest.contract, output=contract.output) != contract:
        raise ValueError("paired experts must preserve external inputs, slots and relevance")
    if not rows or any(len(row) != len(contract.slots) + len(contract.inputs) for row in rows):
        raise ValueError("training rows must supply slot fillings followed by inputs")
    pairs = [(invoke_scoped(source, *row), invoke_scoped(teacher, *row)) for row in rows]
    adapter_contract = Contract((source.manifest.contract.output,), contract.output)
    adapter = fit(adapter_contract, tuple(a for a, _ in pairs), tuple(b for _, b in pairs),
                  cost=adapter_cost)
    if adapter.manifest.contract != adapter_contract:
        raise ValueError("fitted adapter must preserve the requested interface contract")
    return Decoded(source, adapter, contract)


def propose_adapter(incumbent: Module, source: Module, teacher: Module, consumer: Module,
                    rows: Sequence[tuple[Any, ...]], *, decoder_cost: float,
                    fit: AdapterFitter = fit_decoder) -> Proposal:
    if not math.isfinite(decoder_cost) or decoder_cost < 0:
        raise ValueError("decoder cost must be finite and nonnegative")
    contract = incumbent.manifest.contract
    for module in (source, teacher):
        if replace(module.manifest.contract, output=contract.output) != contract:
            raise ValueError("paired experts must preserve external inputs, slots and relevance")
    head = consumer.manifest.contract
    if (head.inputs != (teacher.manifest.contract.output,) or head.slots
            or head.output != contract.output):
        raise ValueError("consumer must accept the teacher interface and produce the task output")
    bridge = fit_interface_bridge(source, teacher, rows, adapter_cost=decoder_cost, fit=fit)
    return Proposal(Decoded(bridge, consumer, contract))


def propose_adapters(incumbent: Module, sources: Sequence[Proposal], teachers: Sequence[Proposal],
        consumers: Sequence[Module], rows: Sequence[tuple[Any, ...]], *,
        max_candidates: int, decoder_cost: float,
        fit: AdapterFitter = fit_decoder, share_alignment: bool = False,
        fitters: Sequence[AdapterFitter] | None = None) -> list[Proposal]:
    if type(max_candidates) is not int or max_candidates < 1:
        raise ValueError("adapter candidate budget must be a positive integer")
    if not math.isfinite(decoder_cost) or decoder_cost < 0:
        raise ValueError("decoder cost must be finite and nonnegative")
    contract = incumbent.manifest.contract
    if not rows or any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("training rows must supply slot fillings followed by inputs")
    sources, teachers, consumers = tuple(sources), tuple(teachers), tuple(consumers)
    family = tuple(fitters) if fitters is not None else (fit,)
    proposals = []
    for source in sources:
        if replace(source.expert.manifest.contract, output=contract.output) != contract:
            continue
        for teacher in teachers:
            if replace(teacher.expert.manifest.contract, output=contract.output) != contract:
                continue
            expected = Contract((teacher.expert.manifest.contract.output,), contract.output)
            for fitter in family:
                bridge: Decoded | None = None
                for consumer in consumers:
                    if consumer.manifest.contract != expected:
                        continue
                    if share_alignment:
                        if bridge is None:
                            bridge = fit_interface_bridge(source.expert, teacher.expert, rows,
                                                           adapter_cost=decoder_cost, fit=fitter)
                        proposal = Proposal(Decoded(bridge, consumer, contract))
                    else:
                        proposal = propose_adapter(incumbent, source.expert, teacher.expert, consumer,
                                                    rows, decoder_cost=decoder_cost, fit=fitter)
                    proposals.append(replace(proposal,
                        constructors=source.constructors + teacher.constructors))
                    if len(proposals) == max_candidates:
                        return proposals
    return proposals


def propose_heads(incumbent: Module, features: Sequence[Proposal], fit: HeadProposer,
                  rows: Sequence[tuple[Any, ...]], labels: Sequence[Any], *,
                  max_features: int, max_heads: int,
                  refine: FeatureRefiner | None = None, max_refinements: int = 0,
                  correct: Callable[[Any, Any], bool] | None = None) -> list[Proposal]:
    if any(type(n) is not int or n < 1 for n in (max_features, max_heads)):
        raise ValueError("feature and head budgets must be positive integers")
    if type(max_refinements) is not int or max_refinements < 0:
        raise ValueError("refinement budget must be a nonnegative integer")
    if max_refinements and (refine is None or correct is None):
        raise ValueError("feature refinement requires a refiner and correctness predicate")
    if not rows or len(rows) != len(labels):
        raise ValueError("head training needs nonempty aligned rows and labels")
    contract = incumbent.manifest.contract
    if any(len(row) != len(contract.slots) + len(contract.inputs) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    features = tuple(features[:max_features])
    if any(replace(p.expert.manifest.contract, output=contract.output) != contract for p in features):
        raise ValueError("features must preserve inputs, slots and relevance")
    targets = tuple(labels)
    proposals = []
    pending = deque(features)
    admitted, refinement_calls = len(features), 0
    while pending:
        feature = pending.popleft()
        observations = tuple(invoke_scoped(feature.expert, *row) for row in rows)
        head_contract = Contract((feature.expert.manifest.contract.output,), contract.output)
        heads = tuple(fit(head_contract, observations, targets, max_heads)[:max_heads])
        for head in heads:
            if head.expert.manifest.contract != head_contract:
                raise ValueError("fitted heads must preserve the requested unary contract")
            proposals.append(Proposal(Decoded(feature.expert, head.expert, contract),
                                      feature.constructors + head.constructors))
        remaining = max_features - admitted
        if refine is not None and correct is not None and remaining and (
                refinement_calls < max_refinements):
            scores = [(sum(bool(correct(invoke_scoped(head.expert, value), target))
                           for value, target in zip(observations, targets, strict=True)), head)
                      for head in heads]
            successes, seed = (min(scores, key=lambda item: (-item[0], item[1].expert.manifest.cost))
                               if scores else (0, None))
            if successes < len(rows):
                refinement_calls += 1
                extra = tuple(refine(feature, None if seed is None else seed.expert,
                                     tuple(rows), targets, remaining)[:remaining])
                if any(replace(p.expert.manifest.contract, output=contract.output) != contract
                       for p in extra):
                    raise ValueError("refined features must preserve inputs, slots and relevance")
                pending.extend(extra)
                admitted += len(extra)
    return proposals


def modal_score(keys: Sequence[Hashable], labels: Sequence[Hashable]) -> int:
    counts: dict[Hashable, Counter[Hashable]] = {}
    for key, label in zip(keys, labels, strict=True):
        counts.setdefault(key, Counter())[label] += 1
    return sum(max(histogram.values()) for histogram in counts.values())


def propose_joint_refinements(feature: Proposal, companions: Sequence[Proposal],
        rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
        max_candidates: int, limit: int, pair_cost: float,
        max_companions: int = 1, max_joint_candidates: int | None = None,
        early_stop: bool = False) -> list[Proposal]:
    if max_joint_candidates is None:
        max_joint_candidates = max_candidates
    if type(early_stop) is not bool:
        raise ValueError("early_stop must be a boolean")
    if any(type(n) is not int or n < 1
           for n in (max_candidates, limit, max_companions, max_joint_candidates)):
        raise ValueError("companion and output budgets must be positive integers")
    if not math.isfinite(pair_cost) or pair_cost < 0:
        raise ValueError("pair cost must be finite and nonnegative")
    if not rows or len(rows) != len(labels):
        raise ValueError("joint refinement needs nonempty aligned rows and labels")
    contract = feature.expert.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    companions = tuple(companions[:max_candidates])
    if any(replace(p.expert.manifest.contract, output=contract.output) != contract
           for p in companions):
        raise ValueError("companion features must preserve inputs, slots and relevance")

    keys = tuple(invoke_scoped(feature.expert, *row) for row in rows)
    baseline = modal_score(keys, labels)
    if early_stop and baseline == len(rows):
        return []
    observations: dict[int, tuple[Hashable, ...]] = {}

    def observe(index: int) -> tuple[Hashable, ...]:
        if index not in observations:
            observations[index] = tuple(invoke_scoped(companions[index].expert, *row) for row in rows)
        return observations[index]

    if not early_stop:
        for index in range(len(companions)):
            observe(index)
    subsets = chain.from_iterable(combinations(range(len(companions)), size)
                                  for size in range(1, min(max_companions, len(companions)) + 1))
    ranked = []
    perfect = 0
    for subset in islice(subsets, max_joint_candidates):
        joint_keys = keys
        for index in subset:
            joint_keys = tuple(zip(joint_keys, observe(index), strict=True))
        successes = modal_score(joint_keys, labels)
        if successes > baseline:
            joined = feature.expert
            constructors = feature.constructors
            for index in subset:
                joined = JointFeature(joined, companions[index].expert, pair_cost)
                constructors += companions[index].constructors
            ranked.append((successes, Proposal(joined, constructors)))
            perfect += int(successes == len(rows))
            if early_stop and perfect >= limit:
                break
    ranked.sort(key=lambda item: -item[0])
    return [proposal for _, proposal in ranked[:limit]]


def fit_categorical_partition(measurement: Module, rows: Sequence[tuple[Any, ...]],
                               labels: Sequence[Hashable], *, encoding_cost: float) -> Proposal:
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("encoding cost must be finite and nonnegative")
    if not rows or len(rows) != len(labels):
        raise ValueError("categorical partition needs nonempty aligned rows and labels")
    contract = measurement.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    counts: dict[Hashable, Counter[Hashable]] = {}
    for row, label in zip(rows, labels, strict=True):
        counts.setdefault(invoke_scoped(measurement, *row), Counter())[label] += 1
    ordered = sorted(counts, key=lambda key: canonical(encode_value(key)))
    codes: dict[Hashable, int] = {}

    def code(label: Hashable) -> int:
        if label not in codes:
            codes[label] = len(codes)
        return codes[label]

    table = {key: code(counts[key].most_common(1)[0][0]) for key in ordered}
    fallback = code(Counter(labels).most_common(1)[0][0])
    definition = {"table": [[encode_value(key), table[key]] for key in ordered],
                  "fallback": fallback}
    constructor = Constructor("learned-categorical-partition", "1", 0,
        canonical({"source": contract.output, "partition": digest(definition),
                   "meaning": "empirical key partition with an unseen-key fallback"}).decode())
    head = Decoder(Contract((contract.output,), constructor.type()), table, fallback, encoding_cost)
    return Proposal(Decoded(measurement, head, replace(contract, output=constructor.type())),
                    (constructor,))
