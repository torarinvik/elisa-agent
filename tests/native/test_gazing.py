"""The native gaze against its Python reference: every look in its order, every place and all that is remembered."""

from __future__ import annotations

import pickle
import random
import sys
from array import array
from collections.abc import Callable, Hashable
from itertools import product
from typing import Any

import pytest
from damaged import refused_when_damaged
from reference.learning.gaze import Gaze as Reference
from repeated import growth

from nca import native
from nca.learning.gaze import Gaze, Glimpse, Position

pytestmark = pytest.mark.skipif(native.load("gaze") is None, reason="needs the native gaze kernel")
VALUES: tuple[Hashable, ...] = ("a", "b", ("c", 1), 3, 2.5)


class World:
    """Blocks that drift or jump over a scene of one to three axes, with a ground, dots or a scene that wraps around."""

    def __init__(self, seed: int, gaze: Callable[..., Any]) -> None:
        self.source = source = random.Random(seed)
        self.log: list[object] = []
        axes = source.choice((1, 2, 2, 2, 3))
        self.shape = tuple(source.randint(1, {1: 40, 2: 14, 3: 7}[axes]) for _ in range(axes))
        self.wraps, self.dots, self.ground = source.random() < .2, source.random() < .3, source.choice((None, "ground"))
        self.gaze = gaze(self.shape, source.choice((0, 3, 10, 30, 80, 1000)), reach=source.choice((1, 2, 3, 5)),
                         idle=source.choice((0, .1, .5, 1)), seed=source.choice((0, 1, "x")))
        self.step, self.jumps = source.choice((1, 1, 2, 4)), source.random() / 2
        self.sizes = {value: tuple(source.choices((1, 2, 3, 4), k=axes)) if source.random() < .3 else (source.randint(1, 3),) * axes
                      for value in VALUES[:source.randint(1, 5)]}
        self.corners = {value: self.anywhere() for value in self.sizes}
        self.moves = {value: self.move() for value in self.sizes}

    def anywhere(self) -> Position:
        return tuple(self.source.randrange(side) // self.step * self.step for side in self.shape)

    def move(self) -> Position:
        return tuple(self.source.choice((-self.step, 0, self.step)) for _ in self.shape)

    def look(self) -> Callable[[Position], Hashable]:
        cells: dict[Position, Hashable] = {}
        for value, corner in self.corners.items():
            if self.source.random() < .9:
                cells.update({tuple(map(sum, zip(corner, offset, strict=True))): value
                              for offset in product(*map(range, self.sizes[value]))})
            if self.source.random() < .04:
                cells[self.anywhere()] = value
        dots = {position for position in product(*map(range, self.shape)) if self.dots and self.source.random() < .2}

        def look(position: Position) -> Hashable:
            self.log.append(position)
            if self.wraps:
                position = tuple(place % side for place, side in zip(position, self.shape, strict=True))
            if position in cells or not all(0 <= place < side for place, side in zip(position, self.shape, strict=True)):
                return cells.get(position)
            return ("dot", sum(position) % 3) if position in dots else self.ground
        return look

    def read(self, glimpse: Glimpse) -> None:
        for _ in range(self.source.choice((0, 3, 9))):
            position = tuple(self.source.randint(-2, side + 1) for side in self.shape)
            self.log += [glimpse.get(position), glimpse.cells.get(position, "none"), glimpse.looks]
        if self.source.random() < .2:
            glimpse.study()
            self.log += [glimpse.studied, glimpse.looks, list(glimpse.seen.items()), glimpse.get((-9,) * len(self.shape))]
        self.log += [[glimpse.where(value) for value in VALUES], glimpse.studied]

    def run(self, between: Callable[[Any], Any] = lambda gaze: gaze) -> list[object]:
        """What is looked at and found, where ``between`` may put another gaze in the place of this one before any frame."""
        for _ in range(self.source.randint(1, 20)):
            gaze = self.gaze = between(self.gaze)
            glimpse = gaze.frame(self.look(), self.source.choice((0, 0, 2, 5, -3)))
            self.log += [list(glimpse.places.items()), list(glimpse.seen.items()), glimpse.looks, list(gaze.known.items()), dict(gaze.moved),
                         list(gaze.sides.items()), dict(gaze.strides), set(gaze.anchored), set(gaze.ignored)]
            self.read(glimpse)
            gaze.close(glimpse)
            self.log += [gaze.frames, gaze.looks, gaze.spent()]
            for value, corner in self.corners.items():
                moved = tuple(map(sum, zip(corner, self.moves[value], strict=True)))
                within = all(0 <= place < side for place, side in zip(moved, self.shape, strict=True))
                self.corners[value] = self.anywhere() if self.source.random() < self.jumps else moved if within else corner
                self.moves[value] = self.move() if self.source.random() < .1 else self.moves[value]
        return self.log


def test_random_scenes_are_looked_at_as_the_reference_does() -> None:
    for seed in range(400):
        assert World(seed, Gaze).run() == World(seed, Reference).run(), seed


def reopened(gaze: Gaze) -> Gaze:
    opened = pickle.loads(pickle.dumps(gaze))
    assert opened.__getstate__()["_last"] == gaze.__getstate__()["_last"]
    return opened


def test_a_gaze_that_was_saved_looks_on_as_if_it_had_not_been() -> None:
    for seed in range(200):
        assert World(seed, Gaze).run(reopened) == World(seed, Reference).run(), seed


def test_a_damaged_gaze_is_refused_and_one_that_is_opened_can_look() -> None:
    kernel, refused = native.required("gaze"), 0
    for seed in range(40):
        world = World(seed, Gaze)
        world.run()
        gaze = world.gaze

        def used(image: bytes, gaze: Gaze = gaze) -> None:
            last = kernel.resumed(image)
            try:
                kernel.prepare_gaze(gaze._scene, last)
                kernel.look_at_frame(gaze._scene, last, 50, 50, .5, {(1,) * len(gaze.shape): "a"}.get, dict(gaze._names))
            except kernel.GazeError:
                pass
        refused += refused_when_damaged(gaze.__getstate__()["_last"], used, kernel.SavedLearnerError, 100)
    assert refused > 0
    short, long = (kernel.gaze_scene(array("q", (side,)), array("q", range(side)), 2) for side in (2, 9))
    last = kernel.look_at_frame(long, kernel.new_gaze(1), 5, 5, 1.0, {}.get, {})
    with pytest.raises(kernel.GazeError):
        kernel.look_at_frame(short, last, 5, 5, 1.0, {}.get, {})


def test_a_look_that_fails_leaves_the_gaze_as_it_was() -> None:
    cells = {(x, y): "block" for x in range(4, 7) for y in range(4, 7)}
    gaze, twin = Gaze((16, 16), 60, reach=4), Gaze((16, 16), 60, reach=4)
    for _ in range(5):
        gaze.frame(cells.get)
        twin.frame(cells.get)

    left = [20]

    def fails(position: Position) -> Hashable:
        left[0] -= 1
        if left[0] < 0:
            raise LookupError(position)
        return cells.get(position, ("new", position))
    with pytest.raises(LookupError):
        gaze.frame(fails)
    glimpses = gaze.frame(cells.get), twin.frame(cells.get)
    assert glimpses[0].seen == glimpses[1].seen and gaze.known == twin.known and gaze.frames == twin.frames
    left[0] = 100
    glimpse = gaze.frame(fails)
    seen = glimpse.seen
    with pytest.raises(LookupError):
        glimpse.study()
    assert glimpse.seen == seen and glimpse.studied == 0


def test_settings_without_a_meaning_are_refused() -> None:
    for wrong in ({"shape": ()}, {"shape": (4, 0)}, {"budget": -1}, {"reach": 0}, {"reach": 1 << 20}, {"idle": 1.5}):
        with pytest.raises(ValueError, match="reach"):
            Gaze(**{"shape": (8, 8), "budget": 4, "reach": 2, **wrong})  # type: ignore[arg-type]


@pytest.mark.skipif(sys.platform == "win32", reason="reads the process's memory")
def test_looking_again_and_again_keeps_no_memory() -> None:
    scene = """
from nca.learning.gaze import Gaze
gaze = Gaze((32, 32), 200, reach=5)
def frame(number):
    left, top = number * 5 % 28, number * 11 % 28
    glimpse = gaze.frame({(left + x, top + y): "block" for x in range(3) for y in range(3)}.get)
    glimpse.study()
    gaze.close(glimpse)
"""
    assert growth(scene, "frame(number)", 300, 3000) < .1
