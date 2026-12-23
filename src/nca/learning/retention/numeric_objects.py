"""Retain acquired numeric interfaces as versioned model artifacts (§36.16)."""

import math
from collections.abc import Callable
from dataclasses import replace
from typing import Any

from nca.abi import Module
from nca.learning.discovery import FeatureTree
from nca.learning.numeric import PartitionEncoder, RegionsEncoder
from nca.objects import Primitive, Ref, Store, digest, manifest_data
from nca.packages import install, resolve_binding
from nca.learning.projections import PolynomialEncoder, ProjectionEncoder, PrototypeEncoder
from nca.learning.retention.graphs import chosen_exports, keep_graph
from nca.learning.retention.tree_objects import tree_object


Binding = tuple[Ref, int]
Encoder = PartitionEncoder | RegionsEncoder | ProjectionEncoder | PolynomialEncoder | PrototypeEncoder
_ENCODERS = (PartitionEncoder, RegionsEncoder, ProjectionEncoder, PolynomialEncoder, PrototypeEncoder)


def _measurement(dependencies: tuple[tuple[Module, ...], ...], index: int) -> Module:
    measurement: Module = chosen_exports("numeric encoder", dependencies, (index,), 1)[0]
    return measurement


def load_partition(manifest: dict[str, Any], index: int, cost: float, boundary: float,
                   dependencies: tuple[tuple[Module, ...], ...]) -> PartitionEncoder:
    encoder = PartitionEncoder(_measurement(dependencies, index), boundary, cost)
    encoder.manifest = replace(encoder.manifest, module_id=manifest["module_id"])
    return encoder


def load_regions(manifest: dict[str, Any], index: int, cost: float, boundaries: list[float],
                 dependencies: tuple[tuple[Module, ...], ...]) -> RegionsEncoder:
    if any(type(b) is not float or not math.isfinite(b) for b in boundaries) or any(
            a >= b for a, b in zip(boundaries, boundaries[1:])):
        raise ValueError("region boundaries must be finite floats in increasing order")
    encoder = RegionsEncoder(_measurement(dependencies, index), tuple(boundaries), cost)
    encoder.manifest = replace(encoder.manifest, module_id=manifest["module_id"])
    return encoder


def load_projection(manifest: dict[str, Any], index: int, cost: float, direction: list[float],
                    dependencies: tuple[tuple[Module, ...], ...]) -> ProjectionEncoder:
    encoder = ProjectionEncoder(_measurement(dependencies, index), tuple(direction), cost)
    encoder.manifest = replace(encoder.manifest, module_id=manifest["module_id"])
    return encoder


def load_polynomial(manifest: dict[str, Any], index: int, cost: float, dimension: int,
                    degree: int, max_terms: int,
                    dependencies: tuple[tuple[Module, ...], ...]) -> PolynomialEncoder:
    encoder = PolynomialEncoder(_measurement(dependencies, index), dimension, degree,
                                max_terms=max_terms, cost=cost)
    encoder.manifest = replace(encoder.manifest, module_id=manifest["module_id"])
    return encoder


def load_prototypes(manifest: dict[str, Any], index: int, cost: float, centers: list[list[float]],
                    dependencies: tuple[tuple[Module, ...], ...]) -> PrototypeEncoder:
    encoder = PrototypeEncoder(_measurement(dependencies, index),
                                tuple(tuple(c) for c in centers), cost)
    encoder.manifest = replace(encoder.manifest, module_id=manifest["module_id"])
    return encoder


def _parameters(encoder: Encoder) -> tuple[Callable[..., Encoder], dict[str, Any]]:
    if isinstance(encoder, PrototypeEncoder):
        return load_prototypes, {"centers": [list(c) for c in encoder.centers]}
    if isinstance(encoder, PartitionEncoder):
        return load_partition, {"boundary": encoder.boundary}
    if isinstance(encoder, RegionsEncoder):
        return load_regions, {"boundaries": list(encoder.boundaries)}
    if isinstance(encoder, ProjectionEncoder):
        return load_projection, {"direction": list(encoder.direction)}
    if isinstance(encoder, PolynomialEncoder):
        return load_polynomial, {"dimension": encoder.dimension, "degree": encoder.degree,
                                 "max_terms": max(1, len(encoder.terms))}
    raise TypeError("unsupported fitted encoder runtime")


def _increment(encoder: Encoder) -> float:
    cost = encoder.manifest.cost - encoder.measurement.manifest.cost
    if not math.isfinite(cost) or cost < 0:
        raise ValueError("encoding cost must be finite and nonnegative")
    return cost


def encoder_object(store: Store, encoder: Encoder, binding: Binding, *, size: int) -> Primitive:
    """Snapshot fitted parameters with a verified content-identified measurement.

    Store the generated constructor first. Factories reconstruct metadata from
    parameters/dependencies; Primitive.load checks it. External code fidelity is
    assumed. Size declares only this stage, not its dependency closure.
    """
    reference, index = binding
    resolve_binding(store, reference, index, encoder.measurement)
    factory, parameters = _parameters(encoder)
    arguments = {"index": index, "cost": _increment(encoder), **parameters}
    identity = digest({"parameters": arguments, "measurement": reference,
                       "constructor": encoder.constructor.ref})
    manifest = replace(encoder.manifest, module_id=f"learned-numeric/{identity}")
    arguments["manifest"] = manifest_data(manifest)
    return Primitive(manifest, f"nca/{factory.__name__.removeprefix('load_')}@1", arguments,
                     size=size, dependencies=(reference,))


def store_encoder_chain(store: Store, encoder: Module, bind: Callable[[Module], Binding], *,
                        size: int) -> Binding:
    """Retain a fitted chain without copying the external measurement implementation.

    The binder must identify the original external leaf faithfully. Reconstruct
    each saved predecessor before rebinding its successor; no trained module is
    mutated. The returned binding names the final encoder. Constructors and
    dependency artifacts are admitted in order; no active library is changed.
    """
    return _keep_encoders(store, (encoder,), bind, size)[0][0]


def _keep_encoders(store: Store, roots: tuple[Module, ...], bind: Callable[[Module], Binding],
                   size: int) -> list[tuple[Binding, Module]]:
    """The binding of each root and what it is once restored, its fitted encoders kept before it."""
    def keep(node: Module, parts: list[tuple[Binding, Module]]) -> tuple[Binding, Module]:
        if not isinstance(node, _ENCODERS):
            binding = bind(node)
            return binding, resolve_binding(store, *binding, node)
        binding, restored = parts[0]
        factory, parameters = _parameters(node)
        rebound = factory(manifest=manifest_data(node.manifest), index=0,
                          cost=_increment(node), dependencies=((restored,),), **parameters)
        if rebound.manifest != node.manifest:
            raise ValueError("restored predecessor changed fitted encoder metadata")
        store.put(node.constructor)
        reference = store.put(encoder_object(store, rebound, binding, size=size))
        return (reference, 0), install(store, reference)[0]

    return keep_graph(roots, lambda node: (node.measurement,) if isinstance(node, _ENCODERS) else (), keep)


def store_numeric_tree(store: Store, tree: FeatureTree, bind: Callable[[Module], Binding], *,
                       tree_size: int, encoder_size: int) -> Ref:
    """Retain a tree with acquired numeric encoders and any already identified features.

    The binder identifies measurement scopes or existing features. Reconstructed
    encoders preserve behavior by their faithful parameter factories; equality
    is not inferred merely from matching contracts. No library names or active
    routes are changed. Sizes are caller-declared resident bytes per artifact.
    """
    bindings, features = zip(*_keep_encoders(store, tree.features, bind, encoder_size), strict=True) if tree.features else ((), ())
    rebound = FeatureTree(features, tree.root, tree.manifest)
    return store.put(tree_object(store, rebound, bindings, size=tree_size))
