"""What an expert made of others declares, told natively and by the Python that this replaced."""

from random import Random

import pytest
from reference.combined import combined as reference
from repeated import growth
from without_kernel import without_kernel

from nca import native
from nca.abi import Calls, Contract, Manifest
from nca.learning.discovery import combined

pytestmark = pytest.mark.skipif(native.load("discovery") is None, reason="needs the native kernel")

EFFECTS = ("random", "io", "clock", "Zufälle")


def _calls(draw: Random, slots: int) -> tuple[Calls, ...]:
    return tuple(Calls(draw.randrange(9) / 4, draw.randrange(5) / 2) for _ in range(slots))


def _manifest(draw: Random, slots: int) -> Manifest:
    contract = Contract(("given",), "answer", tuple(((f"a{at}",), "b") for at in range(slots)))
    return Manifest("part", "1", contract, cost=draw.randrange(1, 40) / 8,
                    calls=_calls(draw, slots if draw.random() < 0.9 else 0),
                    expected_calls=_calls(draw, slots) if draw.random() < 0.5 else None,
                    effects=frozenset(draw.sample(EFFECTS, draw.randrange(4))) if draw.random() < 0.9 else None)


def test_the_whole_declares_what_its_parts_do_together() -> None:
    for seed in range(1500):
        draw = Random(seed)
        slots, overhead = draw.randrange(4), draw.randrange(8) / 4
        parts = [_manifest(draw, slots) for _ in range(draw.randint(1, 6))]
        assert combined(parts, overhead) == reference(parts, overhead), seed


def test_a_part_without_slots_calls_none_and_no_parts_call_nothing() -> None:
    draw = Random(1)
    head, part = _manifest(draw, 0), Manifest("part", "1", Contract(("given",), "answer", ((("a",), "b"),)), calls=(Calls(2, 1),))
    assert combined([part, head])["calls"] == (Calls(2, 1),)
    assert combined([], 1.5, slots=2) == {"cost": 1.5, "calls": (Calls(), Calls()), "expected_calls": (Calls(), Calls()),
                                          "effects": frozenset()}


def test_what_cannot_be_combined_is_refused() -> None:
    kernel = native.required("discovery")
    one, two = (_manifest(Random(1), slots) for slots in (1, 2))
    with pytest.raises(kernel.NumberingError, match="Malformed"):
        combined([one, two])
    with pytest.raises(TypeError):
        combined([Manifest("part", "1", one.contract, cost="much")])  # type: ignore[arg-type]
    with without_kernel("discovery"), pytest.raises(RuntimeError, match="discovery"):
        combined([one])


def test_combining_keeps_no_memory() -> None:
    prepare = """
from nca.abi import Calls, Contract, Manifest
from nca.learning.discovery import combined
contract = Contract(("given",), "answer", ((("a",), "b"),))
parts = [Manifest("part", "1", contract, calls=(Calls(1, 2),), expected_calls=(Calls(1, 1),), effects=frozenset({"io", "clock"}))] * 5
"""
    assert growth(prepare, "combined(parts, 1.0)", 2000, 40000) < 1 << 20
