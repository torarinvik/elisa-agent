"""How evenly the kernel spreads positions over arguments, and what it refuses."""

from itertools import product

import pytest

from nca import native


def test_native_assignment_loads_and_capacity() -> None:
    kernel = native.load("assignment")
    if kernel is None:
        pytest.skip("native assignment kernel unavailable or disabled")
    for arity, size in [(2, 11), (3, 6), (8, 3), (32, 2), (65, 1)]:
        total = arity ** size
        choices = product(range(arity), repeat=size)
        ranked = sorted(enumerate(choices), key=lambda pair: max(
            pair[1].count(digit) for digit in range(arity)))
        expected = [code for code, _ in ranked]
        assert kernel.order(arity, size, total) == expected
        assert kernel.order(arity, size, total - 1) == []
    maximum = 2**63 - 1
    assert kernel.order(2, 63, maximum) == []
    assert kernel.order(maximum, 2, maximum) == []
    assert kernel.order(1, maximum, 1) == [0]
