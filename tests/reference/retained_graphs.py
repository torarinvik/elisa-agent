"""Graphs of learned parts, their trees and their exports as Python walked and read them before the kernel ``graphs`` did."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from typing import Any

from nca.learning.discovery import _Decision
from nca.objects import Json
from nca.value_codec import decode_value, encode_value


def keep_graph(roots: Sequence[Any], parts: Callable[[Any], tuple[Any, ...]], keep: Callable[[Any, list[Any]], Any]) -> list[Any]:
    saved: dict[int, Any] = {}
    active: set[int] = set()
    pending = [(root, False) for root in reversed(roots)]
    while pending:
        node, leaving = pending.pop()
        identity = id(node)
        if identity in saved:
            continue
        children = parts(node)
        if not leaving:
            if identity in active:
                raise ValueError("acquired model graph contains a cycle")
            active.add(identity)
            pending.append((node, True))
            pending.extend((child, False) for child in reversed(children))
            continue
        saved[identity] = keep(node, [saved[id(child)] for child in children])
        active.remove(identity)
    return [saved[id(root)] for root in roots]


def chosen_exports(kind: str, dependencies: Sequence[Sequence[Any]], indices: Sequence[Any], count: int = -1) -> list[Any]:
    if len(dependencies) != len(indices) or count >= 0 and len(dependencies) != count:
        raise ValueError(f"{kind} needs aligned dependency scopes and export positions")
    selected = []
    for exports, index in zip(dependencies, indices, strict=True):
        if type(index) is not int or not 0 <= index < len(exports):
            raise ValueError(f"invalid {kind} export position")
        selected.append(exports[index])
    return selected


def tree_table(root: _Decision) -> list[dict[str, Json]]:
    ordered = [root]
    positions = {root: 0}
    nodes: list[dict[str, Json]] = []
    for node in ordered:
        children: list[Json] = []
        for key, child in node.children.items():
            if child in positions:
                raise ValueError("stored structure must be a tree without shared or cyclic nodes")
            positions[child] = len(ordered)
            ordered.append(child)
            children.append([encode_value(key), positions[child]])
        nodes.append({"chosen": encode_value(node.fallback), "feature": node.feature,
                      "counts": [[encode_value(label), count] for label, count in node.counts],
                      "children": children})
    return nodes


def read_table(nodes: list[dict[str, Any]], features: int) -> _Decision:
    if not nodes:
        raise ValueError("tree data needs nodes and aligned feature bindings")
    decoded = [_Decision(decode_value(node["chosen"]), tuple((decode_value(label), count) for label, count in node["counts"]))
               for node in nodes]
    for position, (data, node) in enumerate(zip(nodes, decoded, strict=True)):
        feature = data["feature"]
        if feature is not None and (type(feature) is not int or not 0 <= feature < features):
            raise ValueError("invalid tree feature position")
        node.feature = feature
        for key, child in data["children"]:
            if type(child) is not int or not position < child < len(nodes):
                raise ValueError("tree child positions must point forward")
            key = decode_value(key)
            if key in node.children:
                raise ValueError("duplicate tree key")
            node.children[key] = decoded[child]
    return decoded[0]
