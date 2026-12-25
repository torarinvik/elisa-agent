"""Ranked vocabulary declarations and per-position readout."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from functools import cached_property
from nca.buffers import doubles, flat, greatest, in_rows, kept, wholes
from nca.ladder import RankedReading
from nca.priors import _kernel


@dataclass(frozen=True)
class RankedVocabulary:
    """Symbols and their arities, the alphabet of a prefix format."""

    symbols: tuple[str, ...]
    arities: tuple[int, ...]

    def __post_init__(self) -> None:
        if (not self.symbols or len(self.symbols) != len(self.arities)
                or len(set(self.symbols)) != len(self.symbols)
                or any(isinstance(a, bool) or not isinstance(a, int) or a < 0
                       for a in self.arities)):
            raise ValueError("a ranked vocabulary needs distinct symbols, each with a "
                             "nonnegative integer arity")

    @cached_property
    def order(self) -> tuple[int, ...]:
        """The distinct arities in increasing order: the decoder's alphabet."""
        return tuple(sorted(set(self.arities)))

    @cached_property
    def decision(self) -> tuple[tuple[int, ...], ...]:
        """The grouped decision a parser needs of every symbol: its arity, one
        group of classes per entry of ``order``."""
        return tuple(tuple(c for c, a in enumerate(self.arities) if a == arity)
                     for arity in self.order)

    def group(self, arity: int) -> tuple[int, ...]:
        """The classes of arity ``arity``."""
        return self.decision[self.order.index(arity)]

    @cached_property
    def _index(self) -> dict[str, int]:
        return {symbol: c for c, symbol in enumerate(self.symbols)}

    def index(self, symbol: str) -> int:
        return self._index[symbol]

    def arity(self, symbol: str) -> int:
        return self.arities[self._index[symbol]]

    @cached_property
    def class_arities(self) -> memoryview:
        """Each class's arity, for native kernels."""
        return kept(wholes(self.arities))

    @cached_property
    def class_groups(self) -> memoryview:
        """Each class's position in ``order``, for native kernels."""
        return kept(wholes([self.order.index(a) for a in self.arities]))


def _ranks(readings: Sequence[Sequence[float]]) -> memoryview | None:
    """The weights that order each reading's classes, if every reading keeps some apart from its probabilities."""
    if not len(readings) or not all(isinstance(row, RankedReading) for row in readings):
        return None
    return doubles([row.weights for row in readings])


def most_likely(readings: Sequence[Sequence[float]], vocabulary: RankedVocabulary) -> list[str]:
    """Each reading's most probable symbol."""
    symbols, ranks = vocabulary.symbols, _ranks(readings)
    return [symbols[place] for place in greatest(readings if ranks is None else ranks.tolist())]


def arity_masses(readings: Sequence[Sequence[float]], vocabulary: RankedVocabulary) -> memoryview:
    """Group raw readings by arity without applying a calibration or normalization."""
    scores = doubles(readings)
    if scores.shape != (len(readings), len(vocabulary.symbols)):
        raise ValueError("each reading needs one weight for each symbol")
    entries = len(vocabulary.order)
    return in_rows(doubles(_kernel().grouped_masses(flat(scores), vocabulary.class_groups, entries)), len(readings), entries)
