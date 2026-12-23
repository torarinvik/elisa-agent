"""The Python reference of the native gaze (``nca.learning.gaze.Gaze``)."""

from collections.abc import Callable, Hashable, Sequence
from itertools import permutations, product
from math import gcd
from random import Random

from nca.learning.anchors import Scene
from nca.learning.gaze import Glimpse as Shown
from nca.learning.gaze import Look, Position

Grid = tuple[tuple[int, int], ...]
"""For each axis a step and the coordinate, below the step, that the marked positions share."""


class _Spent(Exception):
    """The frame's looks for finding things are used up."""


class Glimpse(Shown):
    """A frame that ``Gaze`` looked at."""

    def __init__(self, look: Look, budget: int, positions: Sequence[Position] = ()) -> None:
        self._look, self.budget, self._positions = look, budget, positions
        self.seen: dict[Position, Hashable] = {}
        self.places: dict[Hashable, Position] = {}
        self.looks = self.studied = 0
        self.studying = False

    def study(self) -> None:
        """Read the whole frame, beyond the budget; its anchors are from then on the whole scene's."""
        self.studying = True
        self._whole = Scene({position: self.get(position) for position in self._positions})
        self.studying = False

    def get(self, position: Position, default: Hashable = None) -> Hashable:
        """The value at ``position``, looking if it was not looked at and a look is left."""
        if position in self.seen:
            return self.seen[position]
        if self.studying or self._whole is not None:
            self.studied += 1
        elif self.looks >= self.budget:
            return default
        else:
            self.looks += 1
        value = self.seen[position] = self._look(position)
        return value


class Gaze:
    """``nca.learning.gaze.Gaze`` in Python."""

    def __init__(self, shape: Sequence[int], budget: int, *, reach: int, idle: float = 0.1,
                 seed: int | str = 0) -> None:
        if budget < 0 or reach < 1 or any(side < 1 for side in shape) or not 0 <= idle <= 1:
            raise ValueError("a budget is non-negative, a reach and the sides of a scene positive, a share within one")
        self.shape, self.budget, self.reach, self.idle = tuple(shape), budget, reach, idle
        self._order = list(product(*(range(side) for side in shape)))
        Random(f"gaze:{seed}").shuffle(self._order)
        self._rings: dict[Grid, list[Position]] = {}
        self._lattices: dict[Grid, list[Position]] = {}
        self._cursor = self._scattered = self._swept = 0
        self._passed: dict[Hashable, int] = {}
        self.sides: dict[Hashable, int] = {}
        self.strides: dict[Hashable, tuple[Position, Position]] = {}
        self._doubted: set[Hashable] = set()
        self.anchored: set[Hashable] = set()
        self.known: dict[Hashable, Position] = {}
        self.moved: dict[Hashable, Position] = {}
        self.ignored: set[Hashable] = set()
        self.frames = self.looks = 0

    def frame(self, look: Look, reserve: int = 0) -> Glimpse:
        """Look at a new frame, keeping ``reserve`` looks back for the caller's own readings."""
        glimpse = Glimpse(look, self.budget, self._order)
        spare = self.budget - reserve

        def see(position: Position) -> Hashable:
            if position not in glimpse.seen and glimpse.looks >= spare:
                raise _Spent
            return glimpse.get(position)

        remembered, self.known = self.known, {}
        try:
            for value, corner in remembered.items():
                found = self._again(see, value, corner)
                if found is not None:
                    self._measure(see, value, found)
                    self.moved[value] = tuple(new - old for new, old in zip(found, corner, strict=True))
                    self.known[value] = glimpse.places[value] = found
                else:
                    self.moved.pop(value, None)
            self._sweep(see, glimpse)
            settled = self._scattered >= len(self._order) and not self._missing()
            for _ in range(int(self.idle * self.budget) if settled else len(self._order)):
                position = self._order[self._cursor]
                self._cursor = (self._cursor + 1) % len(self._order)
                self._scattered += 1
                self._meet(see, glimpse, position)
        except _Spent:
            for value in remembered.keys() - self.known.keys():
                self.moved.pop(value, None)
        self.frames += 1
        return glimpse

    def spent(self) -> float:
        """Looks a frame so far, counting the caller's readings of frames already handed over."""
        return self.looks / self.frames if self.frames else 0.0

    def close(self, glimpse: Glimpse) -> None:
        """Count a frame's looks once its readings are done."""
        self.looks += glimpse.looks

    def _missing(self) -> set[Hashable]:
        """The anchors found before that this frame has not shown."""
        return self.anchored - self.ignored - self.known.keys()

    def _grid(self, value: Hashable) -> Grid:
        """Along each axis, the stride of a block from its first corner if no smaller than its side, else the side."""
        side = self.sides.get(value, 1)
        none = ((0,) * len(self.shape),) * 2
        origin, strides = none if value in self._doubted else self.strides.get(value, none)
        return tuple((stride, start % stride) if stride >= side else (side, 0)
                     for stride, start in zip(strides, origin, strict=True))

    def _sweep(self, see: Callable[[Position], Hashable], glimpse: Glimpse) -> None:
        """Look for each missing block of known side at the positions it must hold one of."""
        missing = self._missing()
        self._passed = {value: count for value, count in self._passed.items() if value in missing}
        for value in [value for value in self.sides if value in missing]:
            while value in self.sides and self._pass(see, glimpse, value):
                self._passed.pop(value)
                if self._grid(value) == ((self.sides[value], 0),) * len(self.shape):
                    self.sides.pop(value)
                self._doubted.add(value)

    def _pass(self, see: Callable[[Position], Hashable], glimpse: Glimpse, value: Hashable) -> bool:
        """Look on at the positions marked for ``value``; whether all of them have now been read without finding it."""
        grid = self._grid(value)
        if grid not in self._lattices:
            self._lattices[grid] = [position for position in self._order
                                    if not any((part - start) % step
                                               for part, (step, start) in zip(position, grid, strict=True))]
        lattice = self._lattices[grid]
        for _ in lattice:
            if value in self.known or value in self.ignored:
                return False
            self._meet(see, glimpse, lattice[self._swept % len(lattice)])
            self._swept += 1
            self._passed[value] = self._passed.get(value, 0) + 1
        return value not in self.known and value not in self.ignored and self._passed.get(value, 0) >= len(lattice)

    def _meet(self, see: Callable[[Position], Hashable], glimpse: Glimpse, position: Position) -> None:
        """Look at a position and follow a value found there to its block."""
        value = see(position)
        if value is None or value in self.ignored:
            return
        corner = self._corner(see, position, value)
        if corner is None or self.known.get(value, corner) != corner:
            self.ignored.add(value)
            self.known.pop(value, None)
            glimpse.places.pop(value, None)
        else:
            self.known[value] = glimpse.places[value] = corner
            self.anchored.add(value)
            self._measure(see, value, corner)

    def _measure(self, see: Callable[[Position], Hashable], value: Hashable, corner: Position) -> None:
        """Note what divides a block's displacements so far and, once, its least run from its corner along an axis."""
        origin, strides = self.strides.get(value, (corner, (0,) * len(corner)))
        self._doubted.discard(value)
        self.strides[value] = origin, tuple(gcd(stride, place - start)
                                            for stride, place, start in zip(strides, corner, origin, strict=True))
        if value in self.sides:
            return
        runs = []
        for axis in range(len(corner)):
            place = list(corner)
            while place[axis] - corner[axis] <= self.reach and see(tuple(place)) == value:
                place[axis] += 1
            runs.append(place[axis] - corner[axis])
        self.sides[value] = min(runs)

    def _near(self, grid: Grid) -> list[Position]:
        """The offsets, nearest first, at which a block on ``grid`` that moved no further than the reach is met."""
        if grid not in self._rings:
            steps = [range(-(self.reach // step) * step, self.reach + step, step) for step, _ in grid]
            self._rings[grid] = sorted((offset for offset in product(*steps) if any(offset)),
                                       key=lambda offset: (max(map(abs, offset)), sum(map(abs, offset)), offset))
        return self._rings[grid]

    def _again(self, see: Callable[[Position], Hashable], value: Hashable, corner: Position) -> Position | None:
        """Where a remembered block is now, or ``None`` if it is not near where it was."""
        if value in self.ignored:
            return None
        moved = self.moved.get(value, ())
        turned = dict.fromkeys(tuple(sign * step for step in turn) for turn in (moved, *permutations(moved))
                               for sign in (1, -1))
        guesses = [tuple(place + step for place, step in zip(corner, offset, strict=True))
                   for offset in (*(turned if any(moved) else ()), (0,) * len(corner),
                                  *self._near(self._grid(value)))]
        for position in guesses:
            if see(position) == value:
                found = self._corner(see, position, value)
                if found is None:
                    self.ignored.add(value)
                return found
        return None

    def _corner(self, see: Callable[[Position], Hashable], position: Position, value: Hashable) -> Position | None:
        """The least corner of the run of ``value`` through ``position``, or ``None`` if it runs past the reach."""
        corner = list(position)
        for axis in range(len(corner)):
            for _ in range(self.reach + 1):
                corner[axis] -= 1
                if see(tuple(corner)) != value:
                    corner[axis] += 1
                    break
            else:
                return None
        return tuple(corner)
