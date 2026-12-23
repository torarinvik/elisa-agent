"""Faithful immutable scalar/tuple values in canonical model data (§36.11), read and written in Elisa."""

from collections.abc import Hashable, Iterable, Mapping
from typing import Any

from nca import native
from nca.objects import Json

REFUSED: Mapping[str, tuple[type[Exception], str]] = {
    "Unsupported": (TypeError, "model values must be JSON scalars or tuples"),
    "Infinite": (ValueError, "canonical encoding needs finite numbers"),
    "Deep": (RecursionError, "tuples lie in one another too deeply")}
"""What is raised for each reason of the kernel's not to write a value."""
UNREADABLE: Mapping[str, tuple[type[Exception], str]] = {**REFUSED, "Unsupported": (ValueError, "invalid encoded model value")}
"""What is raised for each reason not to read one."""
KINDS = str, int, float, bool, type(None), tuple
"""The types of the values that are kept, in the order in which the kernel knows them."""
STORED = (*KINDS, dict, list)
"""Those types, and after them the ones that stored values have."""


def encode_value(value: Any) -> Json:
    """Keep scalars unchanged; recursively tag tuples. Unsupported values fail."""
    return encode_values((value,))[0]


def encode_values(values: Iterable[Any]) -> list[Json]:
    """What ``encode_value`` makes of each value."""
    stored: list[Json] = []
    _called("store", REFUSED, tuple(values), STORED, stored)
    return stored


def decode_value(data: Json) -> Hashable:
    """Decode supported model data without coercing scalar values or tuple shape."""
    return decode_values((data,))[0]


def decode_values(data: Iterable[Json]) -> list[Hashable]:
    """What ``decode_value`` makes of each stored value."""
    values: list[Hashable] = []
    _called("restore", UNREADABLE, tuple(data), STORED, values)
    return values


def encode_table(table: Mapping[Hashable, Hashable]) -> list[list[Json]]:
    """The entries of a mapping as pairs of an encoded key and value, in the order of the bytes that each key is written as."""
    keys = tuple(table)
    pairs = list(map(list, zip(encode_values(keys), encode_values(table.values()), strict=True)))
    return list(map(pairs.__getitem__, _called("order", REFUSED, keys, KINDS)))


def decode_table(pairs: Iterable[Iterable[Json]]) -> tuple[list[Hashable], list[Hashable]]:
    """The keys and the values of such pairs. Whether a key may come twice is the caller's to say."""
    data = tuple(map(tuple, pairs))
    if data and set(map(len, data)) != {2}:
        raise ValueError("a stored table needs pairs of a key and a value")
    keys, values = zip(*data, strict=True) if data else ((), ())
    return decode_values(keys), decode_values(values)


def _called(function: str, refused: Mapping[str, tuple[type[Exception], str]], *arguments: Any) -> Any:
    kernel = native.required("stored_values")
    try:
        return getattr(kernel, function)(*arguments)
    except kernel.ValueTextError as error:
        kind, reason = refused[error.variant]
        raise kind(reason) from None
