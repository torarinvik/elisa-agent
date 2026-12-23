"""Storing values, fitted decoders and the states of trees as it was in Python, to compare the native way with."""

from __future__ import annotations

import json
from collections.abc import Hashable
from dataclasses import replace
from typing import Any

from nca.abi import Contract
from nca.learning.discovery import Decoded, Decoder, FeatureTree, Proposal, TreeStateEncoder, _Decision
from nca.objects import Constructor, Json, Primitive, canonical, contract_data, digest

SCALARS = str, int, float, bool, type(None)


def encode_value(value: Any) -> Json:
    if type(value) is tuple:
        return {"$tuple": [encode_value(item) for item in value]}
    if type(value) not in SCALARS:
        raise TypeError("model values must be JSON scalars or tuples")
    canonical(value)
    return value  # type: ignore[no-any-return]


def decode_value(data: Json) -> Hashable:
    if type(data) is dict and set(data) == {"$tuple"} and type(data["$tuple"]) is list:
        return tuple(decode_value(item) for item in data["$tuple"])
    if type(data) not in SCALARS:
        raise ValueError("invalid encoded model value")
    canonical(data)
    return data  # type: ignore[return-value]


def decoder_object(decoder: Decoder, *, size: int) -> Primitive:
    table = [[encode_value(key), encode_value(value)] for key, value in decoder._table.items()]
    table.sort(key=lambda pair: canonical(pair[0]))
    arguments = {"contract": contract_data(decoder.manifest.contract), "table": table,
                 "fallback": encode_value(decoder.fallback), "cost": decoder.manifest.cost}
    manifest = replace(decoder.manifest, module_id=f"learned-decoder/{digest(arguments)}")
    return Primitive(manifest, "nca/decoder@1", {**arguments, "module_id": manifest.module_id}, size=size)


def factor_tree(tree: FeatureTree, *, encoding_cost: float, decoder_cost: float) -> Proposal:
    records: dict[_Decision, bytes] = {}
    pending = [tree.root]
    while pending:
        node = pending.pop()
        if any(type(label) not in SCALARS for label, _ in node.counts):
            raise TypeError("tree state factoring requires JSON scalar labels")
        records[node] = canonical({"counts": sorted(node.counts, key=lambda item: canonical(item[0])), "chosen": node.fallback})
        pending.extend(node.children.values())
    unique = sorted(set(records.values()))
    positions = {record: index for index, record in enumerate(unique)}
    meaning = canonical({"format": "empirical-node-counts-v1", "target": tree.manifest.contract.output,
                         "states": [json.loads(record) for record in unique]}).decode()
    constructor = Constructor("learned-tree-states", "1", 0, meaning)
    encoder = TreeStateEncoder(tree, constructor, {node: positions[record] for node, record in records.items()}, encoding_cost)
    decoder = Decoder(Contract((constructor.type(),), tree.manifest.contract.output),
                      {positions[record]: node.fallback for node, record in records.items()}, tree.root.fallback, decoder_cost)
    return Proposal(Decoded(encoder, decoder, tree.manifest.contract), (constructor,))
