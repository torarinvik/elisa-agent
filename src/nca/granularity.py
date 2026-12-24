"""How many experts a library should hold, and how large each should be (§61).

Lengths are in bits: the length of a part is the base-two logarithm of how many
behaviours it is one of, and the address of an expert is the logarithm of how
many experts a route may name. A part a caller measures in examples or in any
other unit is accounted the same way, so long as addresses are in that unit.
"""

from __future__ import annotations

from array import array
from collections.abc import Collection, Hashable, Mapping
from dataclasses import dataclass
from typing import Any

from nca import native


def _asked(function: str, *arguments: object) -> Any:
    kernel = native.required("stats")
    try:
        return getattr(kernel, function)(*arguments)
    except kernel.SharingError as error:
        raise ValueError("lengths, contents and addresses must be finite and nonnegative, and counts positive") from error


def saved(length: float, uses: int, address: float) -> float:
    """What one expert of ``length`` named by ``uses`` users saves over a copy held by each (§61.1)."""
    return _asked("parts_saved", length, uses, address)


def balanced(content: float, address: float) -> tuple[float, float]:
    """The size of expert and the length of route at which finding either by trial costs alike (§61.3).

    A route of that many experts of that size holds ``content`` bits. Fewer and larger experts are dearer to
    find than the route, more and smaller ones cheaper. Both numbers must be above nought.
    """
    numbers = array("d", [0.0, 0.0])
    _asked("parts_balanced", content, address, numbers)
    return numbers[0], numbers[1]


def searched(content: float, address: float, steps: int) -> float:
    """The logarithm of the trials that find ``steps`` experts holding ``content`` bits and their route (§61.3)."""
    return _asked("parts_searched", content, address, steps)


@dataclass(frozen=True)
class Library:
    """Parts gathered into experts, the parts left to their users, and what the whole costs to hold (§61.2)."""

    experts: tuple[tuple[frozenset[Hashable], frozenset[Hashable]], ...]
    private: frozenset[Hashable]
    address: float
    cost: float
    apart: float


def gathered(users: Mapping[Hashable, Collection[Hashable]], lengths: Mapping[Hashable, float]) -> Library:
    """Gather parts into experts so that holding them costs least (§61.2).

    ``users`` names who uses each part. Parts with the same users make one expert: it is named once where
    they would be named apart. An expert is kept where it saves over a copy held by each user, at the address
    of the experts kept. Returns the experts, the longest first and those of one length in the order of their
    first parts, each as its parts and its users; the parts left to their users, the address, the cost, and
    the cost with every part held apart by every user.
    """
    parts, numbers = tuple(users), dict[Hashable, int]()
    uses = [(place, numbers.setdefault(user, len(numbers))) for place, part in enumerate(parts) for user in users[part]]
    totals = array("d", [0.0, 0.0, 0.0])
    places = _asked("parts_gathered", array("q", [part for part, _ in uses]), array("q", [user for _, user in uses]),
                    array("d", map(lengths.__getitem__, parts)), totals)
    held: dict[int, list[Hashable]] = {place: [] for place in range(-2, max((-1, *places)) + 1)}
    for part, place in zip(parts, places):
        held[place].append(part)
    experts = tuple((frozenset(held[place]), frozenset(users[held[place][0]])) for place in range(len(held) - 2))
    return Library(experts, frozenset(held[-1]), *totals)
