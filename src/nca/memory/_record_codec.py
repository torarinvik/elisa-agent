"""Translate between verified Elisa record projections and frozen Python records."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from typing import TypedDict

from nca.memory.records import MemoryRecord
from nca.objects import Ref


def _number_value(token: bytes) -> float:
    if token in (b"true", b"false"):
        return token == b"true"
    # The native decoder checks canonical integer syntax before returning
    # the token. Only binary float conversion can change its spelling.
    if ord(".") not in token and ord("e") not in token:
        return int(token)
    value = float(token)
    if repr(value).encode("ascii") != token:
        raise ValueError("noncanonical memory record number")
    return value


class _Fields(TypedDict):
    type_id: bytes
    producer: bytes
    observed_at: bytes
    parents: Sequence[bytes]
    confidence: bytes
    supersedes: bytes


class Value(_Fields):
    payload: bytes


class Replayed(TypedDict):
    position: int
    reference: bytes
    value: Value


class _Run(_Fields):
    length: int


@dataclass(slots=True)
class PageMetadata:
    """Reuse the last matching metadata on one page, skipping empty ancestry."""

    type_token: bytes | None = None
    producer_token: bytes | None = None
    type_id: str = ""
    producer: str = ""
    time_token: bytes | None = None
    confidence_token: bytes | None = None
    observed_at: float = 0.0
    confidence: float | None = None
    parent_tokens: Sequence[bytes] = ()
    parents: tuple[Ref, ...] = ()
    superseded_token: bytes | None = None
    superseded: Ref | None = None


def _read_fields(value: _Fields, metadata: PageMetadata) -> tuple[tuple[Ref, ...], Ref | None]:
    observed = value["observed_at"]
    confidence = value["confidence"]
    if observed != metadata.time_token:
        metadata.observed_at = _number_value(observed)
        metadata.time_token = observed
    if confidence != metadata.confidence_token:
        metadata.confidence = None if confidence == b"null" else _number_value(confidence)
        metadata.confidence_token = confidence
    type_id = value["type_id"]
    producer = value["producer"]
    if type_id != metadata.type_token:
        metadata.type_id = type_id.decode()
        metadata.type_token = type_id
    if producer != metadata.producer_token:
        metadata.producer = producer.decode()
        metadata.producer_token = producer
    parents = value["parents"]
    if parents and parents != metadata.parent_tokens:
        # Elisa verifies every reference as ASCII and checks supersession membership.
        metadata.parents = tuple(map(bytes.decode, parents))
        metadata.parent_tokens = parents
        metadata.superseded_token = None
    supersedes = value["supersedes"]
    if supersedes and supersedes != metadata.superseded_token:
        metadata.superseded = metadata.parents[parents.index(supersedes)]
        metadata.superseded_token = supersedes
    return metadata.parents if parents else (), metadata.superseded if supersedes else None


def record(value: Value, metadata: PageMetadata) -> MemoryRecord:
    parents, superseded = _read_fields(value, metadata)
    return _materialize(value["payload"], metadata, parents, superseded)


# Resolve the frozen record slots once for verified native projections.
# Bind by name so changing the dataclass field order cannot swap values.
_set_type_id = vars(MemoryRecord)["type_id"].__set__
_set_payload = vars(MemoryRecord)["payload"].__set__
_set_producer = vars(MemoryRecord)["producer"].__set__
_set_observed_at = vars(MemoryRecord)["observed_at"].__set__
_set_parents = vars(MemoryRecord)["parents"].__set__
_set_confidence = vars(MemoryRecord)["confidence"].__set__
_set_supersedes = vars(MemoryRecord)["supersedes"].__set__


def _materialize(payload: bytes, metadata: PageMetadata, parents: tuple[Ref, ...], superseded: Ref | None) -> MemoryRecord:
    # Both native projections check
    # canonical types, numeric bounds, producer and ancestry before publication.
    # Each request still gets its own frozen record.
    record = object.__new__(MemoryRecord)
    _set_type_id(record, metadata.type_id)
    _set_payload(record, payload)
    _set_producer(record, metadata.producer)
    _set_observed_at(record, metadata.observed_at)
    _set_parents(record, parents)
    _set_confidence(record, metadata.confidence)
    _set_supersedes(record, superseded)
    return record


def run_records(payloads: Sequence[bytes], runs: Sequence[_Run]) -> Iterator[MemoryRecord]:
    metadata = PageMetadata()
    start = 0
    for run in runs:
        parents, superseded = _read_fields(run, metadata)
        end = start + run["length"]
        for index in range(start, end):
            yield _materialize(payloads[index], metadata, parents, superseded)
        start = end
