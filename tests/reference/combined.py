"""What an expert made of others declares, as it was summed in Python, to compare the native way with."""

from collections.abc import Sequence
from typing import Any

from nca.abi import Calls, Manifest


def total_calls(manifests: Sequence[Manifest], expected: bool = False) -> tuple[Calls, ...]:
    if not manifests:
        return ()
    counts = [(m.expected_calls if expected and m.expected_calls is not None else m.calls) for m in manifests]
    if any(len(count) != len(manifests[0].contract.slots) for count in counts):
        return ()
    return tuple(Calls(sum(c.fixed for c in group), sum(c.per_element for c in group)) for group in zip(*counts, strict=True))


def combined(manifests: Sequence[Manifest], overhead: float) -> dict[str, Any]:
    effects = None if any(m.effects is None for m in manifests) else frozenset().union(*(m.effects for m in manifests))
    return {"cost": sum(m.cost for m in manifests) + overhead, "calls": total_calls(manifests),
            "expected_calls": total_calls(manifests, True) or None, "effects": effects}
