"""Native fitting of decoders against its Python reference, down to which of several equal values is kept."""

from __future__ import annotations

import random
from collections.abc import Hashable

import pytest

from nca import native
from nca.abi import Contract
from nca.learning.discovery import fit_decoder
from nca.learning.references.discovery import fitted_labels

pytestmark = pytest.mark.skipif(native.load("decoders") is None, reason="needs the native decoders kernel")
CONTRACT = Contract(("key",), "label")


def test_random_data_give_the_table_of_the_reference() -> None:
    for seed in range(2000):
        source = random.Random(seed)
        values: tuple[Hashable, ...] = ("a", 1, 1.0, True, 0, False, None, ("x", 2), *range(source.randint(1, 9)))
        keys, labels = (source.choices(values, k=source.randint(1, 40)) for _ in range(2))
        count = min(len(keys), len(labels))
        table, fallback = fitted_labels(keys[:count], labels[:count])
        decoder = fit_decoder(CONTRACT, keys[:count], labels[:count], cost=1.0)
        assert repr(list(decoder._table.items())) == repr(list(table.items())) and repr(decoder.fallback) == repr(fallback)
        assert [decoder.invoke(key) for key in (*values, "never met")] == [table.get(key, fallback) for key in (*values, "never met")]


def test_values_that_cannot_be_told_apart_are_refused() -> None:
    with pytest.raises(TypeError):
        fit_decoder(CONTRACT, [[1]], ["label"], cost=1.0)  # type: ignore[list-item]
    with pytest.raises(TypeError):
        fit_decoder(CONTRACT, ["key"], [[1]], cost=1.0)  # type: ignore[list-item]
