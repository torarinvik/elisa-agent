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
from itertools import chain

from nca import native

Position = tuple[int, ...]
Probe = tuple[Hashable, ...]
_AT, _BESIDE, _TOWARD, _HEAD = 0, 1, 2, 4
"""The kinds of the kernel's rows of probes (``SceneProbes``), and the numbers before a row's position."""
_REFUSALS = {"Shape": "a pool holds probes of this module that fit the number of axes",
             "TooLarge": "turns are found for at most 6 axes, and pools and turns of at most 134,217,728 numbers"}


def _blocks(cells: Mapping[Position, Hashable]) -> dict[Hashable, Position | None]:
    """The least corner of the solid block each value of a scene forms, or ``None`` where it forms none."""
    kinds: dict[Hashable, int] = {}
    values = [kinds.setdefault(value, len(kinds)) for value in cells.values()]
    axes, *others = set(map(len, cells)) or {0}
    if others:
        raise ValueError("the positions of a scene have the same number of axes")
    found = native.required("anchors").anchors(axes, list(chain.from_iterable(cells)), values, len(kinds))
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
    kernel, width = native.required("anchors"), _HEAD + dimensions
    try:
        rows = kernel.pool(len(values), max(reach, 0), dimensions)
    except kernel.PoolError as error:
        raise ValueError(_REFUSALS[error.variant]) from error
    return tuple([beside(values[rows[row + 1]], tuple(rows[row + _HEAD:row + width])) if rows[row] == _BESIDE
                  else toward(values[rows[row + 1]], values[rows[row + 2]], rows[row + 3]) for row in range(0, len(rows), width)])


def turns(probes: Sequence[Probe], dimensions: int) -> tuple[tuple[int, ...], ...]:
    """The ways of turning a pool onto itself: for each, the probe that stands in each probe's place.

    A turn sends each axis to an axis, forwards or backwards. It carries an
    offset to the turned offset and a bearing to the bearing along the turned
    axis, reversed where the axis is. Fixed positions stay. The first turn
    leaves every probe in place. A turn that would carry a probe out of the
    pool is left out.

    A scene of d axes has up to 2^d * d! turns, and each is tried: 46,080 for 6 axes. More axes, or an answer of
    more than 134,217,728 numbers, are refused with ``ValueError``.
    """
    kernel, numbers = native.required("anchors"), {}  # type: tuple[Any, dict[Hashable, int]]
    rows = [number for probe in probes for number in _row(probe, dimensions, numbers)]
    try:
        found = kernel.turns(rows, dimensions)
    except (kernel.PoolError, OverflowError) as error:
        raise ValueError(_REFUSALS[getattr(error, "variant", "Shape")]) from error
    return tuple([tuple(found[start:start + len(probes)]) for start in range(0, len(found), len(probes))]) if probes else (
        ((),) * kernel.turn_count(dimensions))


def _row(probe: Probe, dimensions: int, numbers: dict[Hashable, int]) -> tuple[int, ...]:
    """A probe as the kernel reads it, its values numbered in ``numbers``."""
    kind, *read = probe
    if kind == "toward" and len(read) == 3:
        first, second, axis = read
        row = (_TOWARD, numbers.setdefault(first, len(numbers)), numbers.setdefault(second, len(numbers)), axis, *(0,) * dimensions)
    elif kind == "beside" and len(read) == 2:
        row = (_BESIDE, numbers.setdefault(read[0], len(numbers)), 0, 0, *read[1])
    elif kind == "at" and len(read) == 1:
        row = (_AT, 0, 0, 0, *read[0])
    else:
        row = ()
    if len(row) != _HEAD + dimensions:
        raise ValueError(_REFUSALS["Shape"])
    return row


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
