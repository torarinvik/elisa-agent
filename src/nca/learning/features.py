"""Bounded construction of feature trees from public typed experts (§36.59–60)."""

from array import array
from collections.abc import Callable, Sequence
from dataclasses import replace
from itertools import islice
from typing import Any

from nca import native
from nca.abi import Contract, Module, TypeId
from nca.effects import invoke_scoped
from nca.learning.discovery import Decoded, _total_calls

_MOST = 1 << 62
"""More than any count, for limits beyond the kernel's numbers."""


class AppliedFeature:
    """A slot-free transformation over ordered features of one external input.

    Branches are evaluated separately, even when an object is repeated. No
    purity, caching or shared execution is inferred. Graph retention preserves
    argument positions even when several positions name the same component.
    """

    def __init__(self, transform: Module, features: Sequence[Module]) -> None:
        self.transform, self.features = transform, tuple(features)
        head = transform.manifest
        if not self.features or head.contract.slots or head.contract.polymorphic:
            raise ValueError("feature application needs positive arity and a ground slot-free head")
        source = self.features[0].manifest.contract
        if (tuple(f.manifest.contract.output for f in self.features) != head.contract.inputs
                or any(replace(f.manifest.contract, output=source.output) != source
                       for f in self.features)):
            raise ValueError("feature arguments must match ordered head inputs and external signature")
        manifests = tuple(f.manifest for f in self.features)
        all_manifests = (*manifests, head)
        effects = (None if any(m.effects is None for m in all_manifests)
                   else frozenset().union(*(m.effects for m in all_manifests)))
        self.manifest = replace(head,
            module_id=f"apply({head.ref};{','.join(m.ref for m in manifests)})",
            contract=replace(source, output=head.contract.output),
            cost=sum(m.cost for m in all_manifests), effects=effects,
            calls=_total_calls(manifests), expected_calls=_total_calls(manifests, True) or None)

    def invoke(self, *inputs: Any) -> Any:
        return invoke_scoped(self.transform, *(invoke_scoped(feature, *inputs) for feature in self.features))


def compose_features(seeds: Sequence[Module], transforms: Sequence[Module], *,
                     max_depth: int, limit: int, index_entries: int | None = None,
                     priority: Callable[[Module], float] | None = None,
                     targets: Sequence[TypeId] | None = None) -> list[Module]:
    """Enumerate seeds and compatible feature trees in breadth-first order.

    Depth is maximum transformations on a seed-to-root branch. Seeds share
    external inputs, slots and relevance. Transformations must have a ground,
    positive-arity, slot-free contract; other entries are inapplicable here.
    Construction itself invokes no models. Without truncation all such
    trees through max_depth occur, including cycles and repeated input types.
    Bounds limit this search, not the architecture. The cap counts candidates,
    not scanned metadata. Unary-only ordering is unchanged. For several inputs,
    the leftmost deepest child is the pivot, avoiding duplicate tree generation.
    Branches are not shared at execution. Freeze models before evaluation.
    Repeated library entries remain distinct choices; semantic deduplication
    is not inferred from matching type identifiers or implementations.
    Type indices built on demand preserve supplied order and bounded prefixes
    (§36.62–63), reading a rule only when its library position is reached.
    ``index_entries`` bounds the inputs of rules that are kept by types not
    asked for yet, all of them without it; zero keeps only those of types asked
    for. New types scan the rules read beyond those kept. This trades repeated
    comparisons for fewer unused entries, not a byte cap on what was read, on
    types asked for or on returned models.
    Optional priority scores eligible transformations once, highest first,
    stably within ties (§36.65). Scoring inspects the eligible library before
    construction; its compute and training evidence belong to the caller.
    Scorers must not mutate models or use future certification draws. It changes
    bounded prefixes, never invents rules, and implies no semantic calibration.
    Optional ``targets`` returns only features of those output types, pruning
    seeds and rules outside their backward dependency cone (§36.67). Every
    retained intermediate still counts against ``limit``. This eager metadata
    pass preserves untruncated target trees, not completeness under a cap or
    semantic usefulness. It may cost more when the library is already relevant.
    """
    if type(max_depth) is not int or max_depth < 0:
        raise ValueError("feature depth must be a nonnegative integer")
    if type(limit) is not int or limit < 1:
        raise ValueError("feature limit must be a positive integer")
    if index_entries is not None and (type(index_entries) is not int or index_entries < 0):
        raise ValueError("index entry budget must be a nonnegative integer or None")
    seeds, transforms = tuple(seeds), tuple(transforms)
    if seeds and not all(_same_inputs(seed, seeds[0]) for seed in seeds):
        raise ValueError("feature seeds must share external inputs, slots and relevance")
    if targets is not None and not (requested := frozenset(targets)):
        return []
    kernel = native.required("features")
    types: dict[TypeId, int] = {}
    contracts: dict[int, Contract] = {}
    outputs = array("q", kernel.number_types([seed.manifest.contract.output for seed in seeds], types))
    wanted = array("q", kernel.number_types([] if targets is None else list(requested), types))
    # In the order in which the kernel reads it (`ComposingHeld`).
    caller = (transforms, contracts, types, priority, ("manifest", "contract", "polymorphic", "slots", "inputs", "output"))
    try:
        told = iter(kernel.compose_features(outputs, len(transforms), wanted, min(max_depth, _MOST), min(limit, _MOST),
                                            _MOST if index_entries is None else min(index_entries, _MOST),
                                            priority is not None, caller))
    except kernel.ComposingError as error:
        raise ValueError("feature priorities must be finite" if error.variant == "Unscored" else str(error)) from None
    made: list[Module] = []
    asked: list[Module] = []
    for rule in told:
        output, parts = next(told), list(map(made.__getitem__, islice(told, next(told))))
        made.append(_applied(transforms[rule], contracts[rule], parts) if rule >= 0 else seeds[-1 - rule])
        if targets is None or output in wanted:
            asked.append(made[-1])
    return asked


def _same_inputs(one: Module, other: Module) -> bool:
    """Whether two experts take the same."""
    contract = other.manifest.contract
    return replace(one.manifest.contract, output=contract.output) == contract


def _applied(transform: Module, contract: Contract, parts: Sequence[Module]) -> Module:
    """A transformation of one or several features."""
    return AppliedFeature(transform, parts) if len(parts) > 1 else Decoded(
        parts[0], transform, replace(parts[0].manifest.contract, output=contract.output))
