"""Probes placed by what a scene holds, for a learner that chooses what to look at (THEORY §54.6).

A scene is values at positions, each position a tuple of integers. A value
whose positions form one solid block, every position of the box around them,
marks a place in the scene, an anchor: the block's least corner. A value at a
single position is the smallest such block. A probe reads the value at a fixed
position, the value at an offset from an anchor, or which way one anchor lies
from another along an axis. Where the anchor's value is absent or does not
form one block, or the position read is outside the scene, the reading is
``None``.

The values and their meanings are the caller's. No value is named as an
anchor: every value may be tried as one, and a learner finds which are worth
looking from.
"""

from collections.abc import Hashable, Mapping, Sequence
from itertools import chain, permutations, product

from nca import native

Position = tuple[int, ...]
Probe = tuple[Hashable, ...]


def _blocks(cells: Mapping[Position, Hashable]) -> dict[Hashable, Position | None]:
    """The least corner of the solid block each value of a scene forms, or ``None`` where it forms none."""
    kernel = native.load("anchors")
    if kernel is None:
        raise RuntimeError("finding anchors requires the compiled anchors extension")
    kinds: dict[Hashable, int] = {}
    values = [kinds.setdefault(value, len(kinds)) for value in cells.values()]
    axes, *others = set(map(len, cells)) or {0}
    if others:
        raise ValueError("the positions of a scene have the same number of axes")
    found = kernel.anchors(axes, list(chain.from_iterable(cells)), values, len(kinds))
    marks, corners = found["marks"], found["corners"]
    return {value: tuple(corners[kind * axes:(kind + 1) * axes]) if marks[kind] else None for value, kind in kinds.items()}


class Scene:
    """Values at positions, and where each value that forms one solid block is."""

    def __init__(self, cells: Mapping[Position, Hashable]) -> None:
        self.cells = cells
        self._blocks: dict[Hashable, Position | None] | None = None

    def where(self, value: Hashable) -> Position | None:
        """The least corner of the solid block ``value`` forms, or ``None`` if it is absent or forms none."""
        if self._blocks is None:
            self._blocks = _blocks(self.cells)
        return self._blocks.get(value)


def at(position: Position) -> Probe:
    """The value at a fixed position."""
    return ("at", position)


def beside(value: Hashable, offset: Position) -> Probe:
    """The value at ``offset`` from the corner of the block ``value`` forms."""
    return ("beside", value, offset)


def toward(origin: Hashable, goal: Hashable, axis: int) -> Probe:
    """Which way ``goal`` lies from ``origin`` along ``axis``: -1, 0 or 1."""
    return ("toward", origin, goal, axis)


def pool(values: Sequence[Hashable], reach: int, dimensions: int) -> tuple[Probe, ...]:
    """Every offset within ``reach`` of every value, and every way from one value to another."""
    offsets = [offset for offset in product(range(-reach, reach + 1), repeat=dimensions) if any(offset)]
    return (*(beside(value, offset) for value in values for offset in offsets),
            *(toward(origin, goal, axis) for origin, goal in permutations(values, 2) for axis in range(dimensions)))


def turns(probes: Sequence[Probe], dimensions: int) -> tuple[tuple[int, ...], ...]:
    """The ways of turning a pool onto itself: for each, the probe that stands in each probe's place.

    A turn sends each axis to an axis, forwards or backwards. It carries an
    offset to the turned offset and a bearing to the bearing along the turned
    axis, reversed where the axis is. Fixed positions stay. The first turn
    leaves every probe in place. A turn that would carry a probe out of the
    pool is left out.
    """
    index = {probe: place for place, probe in enumerate(probes)}
    found = []
    for axes in permutations(range(dimensions)):
        for signs in product((1, -1), repeat=dimensions):
            def turned(probe: Probe, axes: tuple[int, ...] = axes, signs: tuple[int, ...] = signs) -> Probe:
                if probe[0] == "beside":
                    offset = [0] * dimensions
                    for axis, step in enumerate(probe[2]):
                        offset[axes[axis]] = signs[axis] * step
                    return beside(probe[1], tuple(offset))
                if probe[0] == "toward":
                    ends = probe[1:3] if signs[probe[3]] > 0 else probe[2:0:-1]
                    return toward(*ends, axes[probe[3]])
                return probe
            places = [index.get(turned(probe)) for probe in probes]
            if None not in places:
                found.append(tuple(places))
    return tuple(sorted(found, key=lambda places: places != tuple(range(len(probes)))))


def read(scene: Scene, probe: Probe) -> Hashable:
    """One probe's reading of a scene."""
    if probe[0] == "at":
        return scene.cells.get(probe[1])
    origin = scene.where(probe[1])
    if origin is None:
        return None
    if probe[0] == "beside":
        return scene.cells.get(tuple(place + step for place, step in zip(origin, probe[2], strict=True)))
    goal = scene.where(probe[2])
    if goal is None:
        return None
    return (goal[probe[3]] > origin[probe[3]]) - (goal[probe[3]] < origin[probe[3]])
