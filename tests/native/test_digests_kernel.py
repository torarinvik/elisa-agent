"""The kernel's digests of values against the same encoding written in Python (THEORY §28.5)."""

from __future__ import annotations

import enum
import math
from collections import OrderedDict, UserDict
from random import Random
from typing import Any

import digests_reference as reference
import numpy as np
import pytest

from nca.abi import Choice
from nca.cache import value_digest


class Level(enum.IntEnum):
    LOW = 1


class Loud(str):
    """A text with an encoding of its own."""

    def encode(self, encoding: str = "utf-8", errors: str = "strict") -> bytes:
        return self.upper().encode(encoding, errors)


class Plain(str):
    """A text that differs from ``str`` by its kind alone."""


def drawn(random: Random, depth: int = 0) -> Any:
    kind = random.randrange(14 if depth < 4 else 9)
    size = random.randint(0, 4)
    match kind:
        case 0: return random.choice((None, True, False, Level.LOW))
        case 1: return random.choice((0, -1, random.randint(-9, 9), random.getrandbits(200), -random.getrandbits(64)))
        case 2: return random.choice((0., -0., 1., -2.5, math.inf, -math.inf, 5e-324, 2.2250738585072014e-308, 1.7976931348623157e308))
        case 3: return random.uniform(-1, 1) * 2. ** random.randint(-1074, 1023)
        case 4: return random.choice((str, str, Loud, Plain))("".join(random.choice("ab\0é😀 ") for _ in range(size)))
        case 5: return np.float64(random.random())
        case 6: return np.arange(size * 3).astype(random.choice((np.int8, np.float32, bool))).reshape(size, 3)[:, ::random.choice((1, 2))]
        case 7: return random.choice((0, 1, "", 1.0, ()))
        case 8: return random.choice((0.1, math.nan, object(), b"bytes", np.int64(3), {1: 2}, np.array([None]))) if random.random() < .1 else 7
        case 9: return Choice(random.randint(0, 5), drawn(random, depth + 1))
        case 10 | 11: return random.choice((list, tuple))(drawn(random, depth + 1) for _ in range(size))
        case _: return random.choice((dict, OrderedDict, UserDict))((random.choice((str, Loud))(random.choice("abcdeé") * random.randint(0, 2)), drawn(random, depth + 1))
                                                                    for _ in range(size))


@pytest.mark.parametrize("first", range(0, 6000, 1000))
def test_digests_match_the_reference(first: int) -> None:
    without = 0
    for seed in range(first, first + 1000):
        value = drawn(Random(seed))
        digest = value_digest(value)
        assert digest == reference.value_digest(value), seed
        without += digest is None
    assert 0 < without < 500


def test_tensors_match_the_reference() -> None:
    torch = pytest.importorskip("torch")
    for value in (torch.arange(6).reshape(2, 3).T, torch.zeros(0), torch.eye(2).to_sparse(), [torch.ones(2, requires_grad=True)]):
        assert value_digest(value) == reference.value_digest(value)
    turned = torch.ones(3, dtype=torch.complex64)
    assert value_digest(turned) == value_digest(turned.numpy())


def test_what_cannot_be_spelled_raises_as_the_reference_does() -> None:
    nested: list[Any] = []
    for _ in range(100_000):
        nested = [nested]
    circular: list[Any] = []
    circular.append(circular)
    for value, error in ((nested, RecursionError), (circular, RecursionError), ("\ud800", UnicodeEncodeError)):
        for digest in (value_digest, reference.value_digest):
            with pytest.raises(error):
                digest(value)
