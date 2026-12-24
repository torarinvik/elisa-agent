"""Looking at a scene within a budget, remembering where things were (THEORY §54.7).

A scene is read one position at a time, and a frame may be read at no more
than ``budget`` positions. A ``Gaze`` spends a frame's looks in three parts.
It first looks again for each block it remembers: where the block would be had
it moved as it last did, or as far along another axis or the other way, then
where it was, and then in widening rings around that place. It keeps back the
looks its caller will ask for. The rest are scattered over positions in a
fixed shuffled order that carries on from frame to frame, and a look that
lands on a value is followed back along each axis to the block's least corner.
Once the scatter has been through the whole scene, it is cut to a share
``idle`` of the budget in frames where every block found before is found
again: there is then nothing known to be missing.

The side of a block is measured when it is first found, and is not given. A
block of side ``w`` holds a position whose coordinates are all multiples of
``w``, so the rings step by ``w``, and a block that is missing is looked for
at those positions of the scene before the scatter (THEORY §54.11). A pass
over them that does not find it forgets the side.

Where a block has been is remembered as a stride along each axis: the
greatest step that divides every displacement of its corner seen so far. A
stride no smaller than the side takes the side's place, counted from the
block's first corner, so a block seen only at every ``g``-th position is
looked for only there (§54.12). A pass that does not find it sets the stride
aside until the block is found again, and goes on to the positions of its
side.

A value found as one block no larger than ``reach`` is an anchor, as in
``anchors.Scene``. A value found at two corners in one frame, or running
further than ``reach``, is not looked for again. Nothing checks that a block is
solid or the only one beyond what the looks happened to show.

The ``Glimpse`` of a frame answers the readings of ``anchors.read``: a position
looked at before in the frame is free, a new one costs a look, and none is
answered once the budget is spent. A frame that is studied is read whole,
beyond the budget, and its anchors are then those of the whole scene: what is
learned from the frame does not depend on what the looks had found in it.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from functools import cached_property
from itertools import product
from math import prod
from random import Random
from types import MappingProxyType
from typing import Any

from nca import native

from .anchors import Scene
from nca.held import Held

Position = tuple[int, ...]
Look = Callable[[Position], Hashable]
_NOTHING, _UNSEEN = -1, -2


def _rows(numbers: Sequence[int], values: Sequence[Hashable], width: int) -> dict[Hashable, Position]:
    """What a native gaze remembers of its values: each has a row of numbers, which its own number begins."""
    rows = tuple(numbers)
    return {values[rows[at]]: rows[at + 1:at + 1 + width] for at in range(0, len(rows), 1 + width)}


def _positions(shape: Position, numbers: Iterable[int]) -> list[Position]:
    """The positions of these numbers in a scene whose positions are numbered row by row."""
    positions = list(product(*map(range, shape)))
    return [positions[number] for number in numbers]


class Glimpse(ABC):
    """What one frame has shown so far, and the places of the anchors found in it."""

    budget: int
    looks: int
    """The looks taken so far, but for those of a study, which ``studied`` counts."""
    studied: int
    seen: dict[Position, Hashable]
    places: dict[Hashable, Position]
    _whole: Scene | None = None

    @abstractmethod
    def study(self) -> None:
        """Read the whole frame, beyond the budget; its anchors are from then on the whole scene's."""

    @abstractmethod
    def get(self, position: Position, default: Hashable = None) -> Hashable:
        """The value at ``position``, looking if it was not looked at and a look is left."""

    @property
    def cells(self) -> Glimpse:
        return self

    def where(self, value: Hashable) -> Position | None:
        """The least corner of the block ``value`` was found to form, or ``None``."""
        return self.places.get(value) if self._whole is None else self._whole.where(value)


class Gaze(Held, settled=("reach", "shape")):
    """Where to look in each frame of a scene of the given shape, and what is remembered between frames.

    The native library looks and remembers; values that are equal are one to it.
    A look that raises an exception ends its frame, and the gaze is then as it
    was before the frame.
    """

    def __init__(self, shape: Sequence[int], budget: int, *, reach: int, idle: float = 0.1,
                 seed: int | str = 0) -> None:
        if budget < 0 or reach < 1 or not shape or any(side < 1 for side in shape) or not 0 <= idle <= 1:
            raise ValueError("a budget is non-negative, a reach and the sides of a scene positive, a share within one")
        self.shape, self.budget, self.reach, self.idle = tuple(shape), budget, reach, idle
        self._native = native.required("gaze")
        self._numbers = array("q", range(prod(shape)))
        Random(f"gaze:{seed}").shuffle(self._numbers)
        self._open()
        self._last = self._native.new_gaze(len(self.shape))
        self._names: dict[Hashable, int] = {}
        self._values: list[Hashable] = []

    def _open(self) -> None:
        """Open the scene, whose looks are scattered in the order of ``_numbers``."""
        self._order = _positions(self.shape, self._numbers)
        try:
            self._scene = self._native.gaze_scene(array("q", self.shape), self._numbers, self.reach)
        except self._native.GazeError:
            raise ValueError("a reach is at most 65536") from None

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the settings and what is remembered, but not what the last frame showed."""
        return self.__dict__ | {"_native": None, "_scene": None, "_order": None, "_last": self._native.saved(self._last)}

    def __setstate__(self, state: dict[str, Any]) -> None:
        kernel = native.required("gaze")
        try:
            last = kernel.resumed(state["_last"])
        except kernel.SavedLearnerError as error:
            raise ValueError("the saved gaze is damaged") from error
        self.__dict__.update(state, _native=kernel, _last=last)
        self._open()

    def frame(self, look: Look, reserve: int = 0) -> Glimpse:
        """Look at a new frame, keeping ``reserve`` looks back for the caller's own readings."""
        self._native.prepare_gaze(self._scene, self._last)
        try:
            self._last = self._native.look_at_frame(self._scene, self._last, self.budget, self.budget - reserve, self.idle,
                                                    look, self._names)
        except BaseException:
            while len(self._names) > len(self._values):
                self._names.popitem()
            raise
        if len(self._names) > len(self._values):
            self._values += list(self._names)[len(self._values):]
        return _Frame(self, look)

    def close(self, glimpse: Glimpse) -> None:
        """Count a frame's looks once its readings are done."""
        self._native.close_frame(self._last, glimpse.looks)

    def spent(self) -> float:
        """Looks a frame so far, counting the caller's readings of frames already handed over."""
        return self.looks / self.frames if self.frames else 0.0

    @property
    def frames(self) -> int:
        return self._native.gaze_frames(self._last)

    @property
    def looks(self) -> int:
        return self._native.gaze_looks(self._last)

    def _rows(self, kind: int, width: int) -> dict[Hashable, Position]:
        return _rows(self._native.gaze_rows(self._last, kind), self._values, width)

    @property
    def known(self) -> Mapping[Hashable, Position]:
        """The least corner of each block found in the last frame."""
        return MappingProxyType(self._rows(0, len(self.shape)))

    @property
    def moved(self) -> Mapping[Hashable, Position]:
        """How each block remembered was last displaced."""
        return MappingProxyType(self._rows(1, len(self.shape)))

    @property
    def strides(self) -> Mapping[Hashable, tuple[Position, Position]]:
        """The first corner of each block found, and what divides its displacements since along each axis."""
        axes = len(self.shape)
        return MappingProxyType({value: (row[:axes], row[axes:]) for value, row in self._rows(2, 2 * axes).items()})

    @property
    def sides(self) -> Mapping[Hashable, int]:
        """The side of each block that was measured."""
        return MappingProxyType({value: side for value, (side,) in self._rows(3, 1).items()})

    @property
    def anchored(self) -> frozenset[Hashable]:
        """The values found as one block at some time."""
        return frozenset(self._rows(4, 0))

    @property
    def ignored(self) -> frozenset[Hashable]:
        """The values not looked for again: they form no single block or run further than the reach."""
        return frozenset(self._rows(5, 0))


class _Frame(Glimpse):
    """A frame that the native library looked at, with the caller's look for further readings."""

    def __init__(self, gaze: Gaze, look: Look) -> None:
        self._native, self._frame, self._scene, self._order = gaze._native, gaze._last, gaze._scene, gaze._order
        self._look, self.budget, self._values, self._named = look, gaze.budget, gaze._values, len(gaze._values)
        # Values seen once the gaze was done with the frame, which it need not know, by how many were seen before.
        self._late: dict[Hashable, int] = {}

    @cached_property
    def places(self) -> dict[Hashable, Position]:
        return _rows(self._native.gaze_rows(self._frame, 0), self._values, len(self._order[0]))

    def _read(self, numbers: Iterable[int]) -> list[Hashable]:
        """The values of these numbers."""
        late = list(self._late)
        return [None if number < 0 else self._values[number] if number < self._named else late[number - self._named]
                for number in numbers]

    def get(self, position: Position, default: Hashable = None) -> Hashable:
        place = array("q", position)
        number = self._native.seen_at(self._frame, place)
        if number != _UNSEEN:
            return self._read((number,))[0]
        if self._whole is None and self.looks >= self.budget:
            return default
        value = self._look(position)
        number = _NOTHING if value is None else self._named + self._late.setdefault(value, len(self._late))
        self._native.note_look(self._frame, place, number, self._whole is not None)
        return value

    def study(self) -> None:
        if self._whole is not None:
            return
        rest = self._native.look_at_rest(self._frame, self._scene, self._look, self._late, self._named)
        numbers = self._native.study_frame(self._frame, self._scene, array("q", rest))
        self._whole = Scene(dict(zip(self._order, self._read(numbers), strict=True)))

    @property
    def looks(self) -> int:
        return self._native.frame_looks(self._frame)

    @property
    def studied(self) -> int:
        return self._native.frame_studied(self._frame)

    @property
    def seen(self) -> dict[Position, Hashable]:
        """The value at each position looked at, in the order of the looks."""
        axes, words = len(self._order[0]), self._native.frame_positions(self._frame)
        values = self._read(self._native.frame_values(self._frame))
        return {tuple(words[at * axes:(at + 1) * axes]): value for at, value in enumerate(values)}
