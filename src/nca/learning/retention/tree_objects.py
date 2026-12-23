"""Persist learned conditional structures as data for the generic tree runtime."""

from collections.abc import Sequence
from dataclasses import replace
from typing import Any

from nca import native
from nca.abi import Module
from nca.learning.discovery import FeatureTree, _Decision
from nca.learning.retention.graphs import chosen_exports
from nca.objects import (Json, Primitive, Ref, Store, digest,
                         manifest_data, manifest_from)
from nca.packages import resolve_binding
from nca.value_codec import REFUSED, STORED, UNREADABLE

# What the kernel is told, in the order in which it reads it (`TreeHeld`).
_CALLER = (STORED, *REFUSED.values(),
           (ValueError, "stored structure must be a tree without shared or cyclic nodes"),
           (ValueError, "tree child positions must point forward"),
           (ValueError, "a stored tree needs whole nodes and valid feature positions"),
           (ValueError, "duplicate tree key"), _Decision)


def load_tree(manifest: dict[str, Any], nodes: list[dict[str, Any]], indices: list[int],
              dependencies: tuple[tuple[Module, ...], ...] = ()) -> FeatureTree:
    """Reconstruct a forward-linked node table without loading feature implementations."""
    features = chosen_exports("tree feature", dependencies, indices)
    decoded: list[_Decision] = []
    native.required("graphs").read_tree(
        (STORED, *UNREADABLE.values(), *_CALLER[4:]), nodes, len(features), int, decoded)
    return FeatureTree(features, decoded[0], manifest_from(manifest))


def tree_object(store: Store, tree: FeatureTree, bindings: Sequence[tuple[Ref, int]], *,
                size: int) -> Primitive:
    """Snapshot a learned tree with verified content-identified feature bindings.

    The caller supplies dependency scopes and export positions. Their identities
    and manifests must match the features used for training. Size declares only
    the interpreter's resident bytes; dependency bytes are accounted separately.
    Scalar and tuple keys/labels are supported; no repr conversion or implicit code copy
    is used. Feature code and weights must remain faithful to their artifacts.
    """
    if len(bindings) != len(tree.features):
        raise ValueError("one binding is required for each trained feature")
    for feature, (reference, index) in zip(tree.features, bindings, strict=True):
        resolve_binding(store, reference, index, feature)
    nodes: list[dict[str, Json]] = []
    native.required("graphs").write_tree(_CALLER, tree.root, [], {}, nodes)
    arguments = {"manifest": manifest_data(tree.manifest), "nodes": nodes,
                 "indices": [index for _, index in bindings]}
    references = tuple(reference for reference, _ in bindings)
    identity = digest({"model": arguments, "dependencies": references})
    manifest = replace(tree.manifest, module_id=f"learned-tree/{identity}")
    arguments["manifest"] = manifest_data(manifest)
    return Primitive(manifest, "nca/tree@1", arguments,
                     size=size, dependencies=references)
