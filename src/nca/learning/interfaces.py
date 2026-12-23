"""Acquire typed bridges from paired expert observations (§36.17)."""

import math
from collections.abc import Callable, Hashable, Sequence
from dataclasses import replace
from typing import Any, Protocol

from nca import native
from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.learning.discovery import Decoded, Decoder, JointFeature, Proposal, fit_decoder
from nca.objects import Constructor, canonical
from nca.value_codec import KINDS, REFUSED


_MOST = 1 << 62
"""More than any count, for limits beyond the kernel's numbers."""


def _cases(contract: Contract, rows: Sequence[tuple[Any, ...]], refusal: str) -> tuple[tuple[Any, ...], ...]:
    """The rows as tuples, where there are some and each has a value for every slot and input."""
    given: list[tuple[tuple[Any, ...], ...]] = []
    if not native.required("discovery").level_rows(rows, len(contract.slots) + len(contract.inputs), given):
        raise ValueError(refusal)
    return given[0]


class AdapterFitter(Protocol):
    def __call__(self, contract: Contract, keys: Sequence[Any], labels: Sequence[Any], *,
                 cost: float) -> Module: ...


def fit_interface_bridge(source: Module, teacher: Module, rows: Sequence[tuple[Any, ...]], *,
                         adapter_cost: float, fit: AdapterFitter = fit_decoder) -> Decoded:
    """Fit a reusable source-to-teacher representation without a consumer (§36.57).

    Source and teacher share external inputs, slots and relevance. The adapter
    connects their declared output types using training pairs only. The result
    retains source and fitted adapter, with no separate teacher dependency.
    Stable data/models and faithful fitters are assumptions. Agreement on these
    pairs does not establish extrapolation.
    Retain the bridge as its own graph root when it should be reusable later.
    """
    if not math.isfinite(adapter_cost) or adapter_cost < 0:
        raise ValueError("adapter cost must be finite and nonnegative")
    contract = teacher.manifest.contract
    if replace(source.manifest.contract, output=contract.output) != contract:
        raise ValueError("paired experts must preserve external inputs, slots and relevance")
    said: list[Any] = []
    taught: list[Any] = []
    native.required("discovery").observe_pairs(invoke_scoped, source, teacher, _cases(
        contract, rows, "training rows must supply slot fillings followed by inputs"), said, taught)
    adapter_contract = Contract((source.manifest.contract.output,), contract.output)
    adapter = fit(adapter_contract, tuple(said), tuple(taught), cost=adapter_cost)
    if adapter.manifest.contract != adapter_contract:
        raise ValueError("fitted adapter must preserve the requested interface contract")
    return Decoded(source, adapter, contract)


def propose_adapter(incumbent: Module, source: Module, teacher: Module, consumer: Module,
                    rows: Sequence[tuple[Any, ...]], *, decoder_cost: float,
                    fit: AdapterFitter = fit_decoder) -> Proposal:
    """Fit a supplied bridge family and propose the completed external route.

    Call only with training rows, e.g. within discover's proposer. Source and
    teacher see the same external inputs/fillings. Their output types need not
    agree. The teacher must output the consumer's input type. The consumer is
    unary and slot-free. The default fitter needs stable, hashable categories;
    alternative fitters receive only the paired training values.
    Teacher agreement is training evidence, not a semantic-equivalence proof;
    select on independent end-to-end outcomes. No risk certificate is implied.
    """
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
    """Acquire a bounded family of typed bridges into supplied consumers (§36.56).

    Use within independent discovery's training callback. Filter source/teacher
    external signatures and unary slot-free consumer contracts through metadata
    only. By default compatible triples spend one fit each, following supplied
    source, teacher and consumer order. Incompatible modules spend no fit budget.
    The bound covers completed candidates; library scanning and fitter computation
    remain caller-controlled. Input sequences are shallow snapshots.
    Propagate source/teacher constructor declarations, but retain no teacher code
    in proposed inference graphs. Stable models/pairs and independent end-to-end
    selection are required; teacher agreement does not certify task correctness.
    Opt-in share_alignment (§36.57) fits one reusable bridge per compatible
    source/teacher pair and shares that model across completed consumer routes.
    It changes the training family for stochastic fitters. Candidate limits still
    count complete routes, and inference values are never cached by this option.
    Explicit fitters (§36.58) override fit and define an ordered alignment family;
    an empty family emits nothing. Order is source/teacher/fitter/consumer, with
    sharing local to each fitter entry. Fitters must accept the paired value
    shapes; errors are not suppressed. Freeze all candidates before evaluation.
    """
    if type(max_candidates) is not int or max_candidates < 1:
        raise ValueError("adapter candidate budget must be a positive integer")
    if not math.isfinite(decoder_cost) or decoder_cost < 0:
        raise ValueError("decoder cost must be finite and nonnegative")
    contract = incumbent.manifest.contract
    cases = _cases(contract, rows, "training rows must supply slot fillings followed by inputs")
    family = tuple(fitters) if fitters is not None else (fit,)

    def fitted(source: Proposal, teacher: Proposal, way: int) -> Decoded:
        return fit_interface_bridge(source.expert, teacher.expert, cases, adapter_cost=decoder_cost, fit=family[way])

    def completed(source: Proposal, teacher: Proposal, bridge: Decoded, consumer: Module) -> Proposal:
        return Proposal(Decoded(bridge, consumer, contract), source.constructors + teacher.constructors)

    routes: list[Proposal] = []
    # In the order in which the kernel reads them (`BridgesHeld`).
    native.required("discovery").bridge_routes(contract, len(family), min(max_candidates, _MOST), share_alignment, {}, (
        tuple(sources), tuple(teachers), tuple(consumers), fitted, completed, [], routes))
    return routes


class HeadProposer(Protocol):
    def __call__(self, contract: Contract, observations: Sequence[Any], targets: Sequence[Any],
                 budget: int) -> Sequence[Proposal]: ...


class FeatureRefiner(Protocol):
    def __call__(self, feature: Proposal, head: Module | None,
                 rows: Sequence[tuple[Any, ...]], targets: Sequence[Any],
                 budget: int) -> Sequence[Proposal]: ...


def propose_heads(incumbent: Module, features: Sequence[Proposal], fit: HeadProposer,
                  rows: Sequence[tuple[Any, ...]], labels: Sequence[Any], *,
                  max_features: int, max_heads: int,
                  refine: FeatureRefiner | None = None, max_refinements: int = 0,
                  correct: Callable[[Any, Any], bool] | None = None) -> list[Proposal]:
    """Acquire arbitrary unary heads on candidate representations (§36.40).

    Call within independent discovery's training callback. Each selected feature
    is observed once per training row; the fitter receives those observations,
    original targets, the required unary contract and a per-feature head budget.
    Retain only a bounded prefix of fitted heads and compose each with its feature.
    Feature/head constructors propagate in dependency order. Their package refs
    do not identify the resulting composite and are not copied to it.
    Optional refinement (§36.44) receives the feature, best training head (or
    None), original training rows/targets and remaining total feature slots.
    It runs only for unresolved training errors, subject to a call budget.
    Replacement proposals own their full constructor declarations, including any
    seed dependencies they actually use. All admitted features, including initial
    and repeated proposals, consume the same max_features budget. Fitting and
    refinement callbacks own their internal computation limits.

    Observations/models must remain stable, and callbacks must not mutate shared
    training payloads. Fitting computation is caller-controlled. This does not
    learn the feature bodies, guarantee representation sufficiency, retain samples
    at inference or provide generalization evidence without whole-task selection.
    """
    if any(type(n) is not int or n < 1 for n in (max_features, max_heads)):
        raise ValueError("feature and head budgets must be positive integers")
    if type(max_refinements) is not int or max_refinements < 0:
        raise ValueError("refinement budget must be a nonnegative integer")
    if max_refinements and (refine is None or correct is None):
        raise ValueError("feature refinement requires a refiner and correctness predicate")
    if not rows or len(rows) != len(labels):
        raise ValueError("head training needs nonempty aligned rows and labels")
    contract = incumbent.manifest.contract
    cases = _cases(contract, rows, "rows must supply slot fillings followed by inputs")
    kernel, targets, given = native.required("discovery"), tuple(labels), tuple(features[:max_features])
    if not kernel.all_preserve(given, contract):
        raise ValueError("features must preserve inputs, slots and relevance")

    def fitted(feature: Proposal, observations: tuple[Any, ...], most: int) -> tuple[Proposal, ...]:
        return tuple(fit(Contract((feature.expert.manifest.contract.output,), contract.output), observations, targets, most)[:most])

    def composed(feature: Proposal, head: Proposal) -> Proposal:
        if head.expert.manifest.contract != Contract((feature.expert.manifest.contract.output,), contract.output):
            raise ValueError("fitted heads must preserve the requested unary contract")
        return Proposal(Decoded(feature.expert, head.expert, contract), feature.constructors + head.constructors)

    def refined(feature: Proposal, head: Proposal | None, most: int) -> tuple[Proposal, ...]:
        assert refine is not None
        extra = tuple(refine(feature, None if head is None else head.expert, tuple(rows), targets, most)[:most])
        if not kernel.all_preserve(extra, contract):
            raise ValueError("refined features must preserve inputs, slots and relevance")
        return extra

    routes: list[Proposal] = []
    # In the order in which the kernel reads them (`HeadsHeld`).
    kernel.search_heads(max_features, max_heads, 0 if refine is None else max_refinements, None, (
        list(given), cases, targets, invoke_scoped, fitted, composed, correct, refined, [None, None], routes))
    return routes


def propose_joint_refinements(feature: Proposal, companions: Sequence[Proposal],
        rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
        max_candidates: int, limit: int, pair_cost: float,
        max_companions: int = 1, max_joint_candidates: int | None = None,
        early_stop: bool = False) -> list[Proposal]:
    """Resolve empirical category ambiguity by pairing representations (§36.45).

    Observe the seed once per training row and each bounded companion once.
    Rank joint features by modal training successes, retaining only strict gains
    over the seed and at most limit outputs. Ties retain companion order. Stable
    hashable keys/labels and observations are required. Use within a training-only
    FeatureRefiner; categorical modal gains need not help another head family or
    generalize. Returned features retain their original implementations, not data.
    Optional bounded lookahead (§36.47) scores companion subsets smallest first,
    index order within each size. max_joint_candidates bounds scored subsets
    (default max_candidates), including non-improving subsets. No intermediate
    gain is required. Snapshots trade temporary memory for one observation per
    supplied companion; the retained product is left-associated in subset order.
    Opt-in ``early_stop`` (§36.70) observes companions only when used and stops
    once limit candidates score every training row correctly. A perfect seed
    needs no refinement. With frozen observations and stable ties this returns
    the same proposals, but skips unused executions and their effects. It is
    training compute control, not independent evidence of generalization.
    """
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
    cases = _cases(contract, rows, "rows must supply slot fillings followed by inputs")
    kernel, tried = native.required("discovery"), tuple(companions[:max_candidates])
    if not kernel.all_preserve(tried, contract):
        raise ValueError("companion features must preserve inputs, slots and relevance")

    def joined(left: Proposal, right: Proposal) -> Proposal:
        return Proposal(JointFeature(left.expert, right.expert, pair_cost), left.constructors + right.constructors)

    found: list[Proposal] = []
    # In the order in which the kernel reads them (`CompanionsHeld`).
    kernel.join_companions(min(max_companions, _MOST), min(max_joint_candidates, _MOST), min(limit, _MOST), early_stop, (
        feature, tried, cases, tuple(labels), invoke_scoped, joined, found))
    return found


def fit_categorical_partition(measurement: Module, rows: Sequence[tuple[Any, ...]],
                               labels: Sequence[Hashable], *, encoding_cost: float) -> Proposal:
    """Learn a typed quotient of observed keys by modal target category (§36.48).

    Keys must be stable hashable JSON scalars/tuples; category names need only
    stable hashing/equality. Codes follow the byte order of the keys as canonical JSON, making the learned
    partition invariant to a bijective category renaming with unchanged modal
    choices. Modal ties retain training occurrence order. Unseen keys use a code
    for the global modal category, possibly absent among observed key modes.
    Category labels and training rows are not retained, only key-to-code wiring.
    Training modal accuracy is preserved by a categorical head, not necessarily
    other head families or tasks. Select composed candidates independently.
    Store returned constructor declarations before retaining the composed graph.
    """
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("encoding cost must be finite and nonnegative")
    if not rows or len(rows) != len(labels):
        raise ValueError("categorical partition needs nonempty aligned rows and labels")
    contract = measurement.manifest.contract
    cases = _cases(contract, rows, "rows must supply slot fillings followed by inputs")
    codes: dict[Hashable, int] = {}
    fallback: list[int] = []
    # In the order in which the kernel reads them (`QuotientHeld`).
    partition = native.required("discovery").fit_quotient(KINDS, (
        measurement, cases, tuple(labels), invoke_scoped, codes, fallback, tuple(REFUSED.values()))).hex()
    constructor = Constructor("learned-categorical-partition", "1", 0,
        canonical({"source": contract.output, "partition": f"sha256:{partition}",
                   "meaning": "empirical key partition with an unseen-key fallback"}).decode())
    partitioned = constructor.type()
    head = Decoder(Contract((contract.output,), partitioned), codes, fallback[0], encoding_cost)
    return Proposal(Decoded(measurement, head, replace(contract, output=partitioned)), (constructor,))
