"""Integer symbol validation and lossless native alphabet encoding."""

from __future__ import annotations

from array import array
from collections.abc import Sequence
from functools import lru_cache
from typing import Any

from nca.buffers import kept, wholes


def _integer_symbols(symbols: Any) -> bool:
    """Whether these are whole numbers in a row, of any size."""
    try:
        return wholes(symbols).ndim == 1
    except OverflowError:
        return all(isinstance(symbol, int) or hasattr(symbol, "__index__") for symbol in symbols)
    except (TypeError, ValueError):
        return False


@lru_cache(maxsize=32)
def _dense_alphabet_needed(alphabet: tuple[int, ...]) -> bool:
    return any(not -(2**63) <= int(a) < 2**63 for a in alphabet)


@lru_cache(maxsize=32)
def _dense_native_alphabet(size: int) -> memoryview:
    return kept(wholes(range(size)))


@lru_cache(maxsize=32)
def _native_alphabet(alphabet: tuple[int, ...]) -> memoryview:
    """Immutable native buffer shared by priors with the same alphabet."""
    if _dense_alphabet_needed(alphabet):
        return _dense_native_alphabet(len(alphabet))
    return kept(wholes(alphabet))


def _native_symbol_pair(alphabet: tuple[int, ...], selected: Sequence[int]) -> tuple[memoryview, memoryview]:
    if not _dense_alphabet_needed(alphabet):
        try:
            return _native_alphabet(alphabet), wholes(selected)
        except OverflowError:
            pass  # A symbol beyond 64 bits is known by its place, as in an alphabet that has such symbols.
    indices: dict[int, int] = {}
    for j, symbol in enumerate(alphabet):
        indices.setdefault(int(symbol), j)
    return _dense_native_alphabet(len(alphabet)), wholes(array("q", (indices.get(int(symbol), -1) for symbol in selected)))


def _native_decoded_symbols(alphabet: tuple[int, ...], selected: Sequence[int]) -> tuple[int, ...]:
    if _dense_alphabet_needed(alphabet):
        return tuple(int(alphabet[int(index)]) for index in selected)
    return tuple(int(symbol) for symbol in selected)
