from collections.abc import Hashable
from itertools import product
from random import Random

import pytest
from structure_references import reference_anchors, reference_pool, reference_turns

from nca import native
from nca.learning.anchors import Scene, at, beside, pool, read, toward, turns
from nca.learning.inquiry import Inquiry


def test_a_value_forming_one_solid_block_marks_a_place_and_a_scattered_one_does_not() -> None:
    scene = Scene({(0, 0): "a", (1, 0): "b", (2, 1): "b", (0, 1): "c", (1, 1): "d", (2, 0): "d"})
    assert scene.where("a") == (0, 0) and scene.where("b") is None and scene.where("z") is None
    block = {(x, y): "plain" for x in range(6) for y in range(6)} | {(x, y): "block" for x in (2, 3) for y in (3, 4)}
    assert Scene(block).where("block") == (2, 3) and Scene(block).where("plain") is None
    assert Scene(block | {(5, 5): "block"}).where("block") is None


def test_probes_read_fixed_places_offsets_from_anchors_and_bearings() -> None:
    scene = Scene({(0, 0): "a", (1, 0): "b", (2, 1): "b", (0, 1): "c", (1, 1): "d", (2, 0): "d"})
    assert read(scene, at((1, 0))) == "b" and read(scene, at((5, 5))) is None
    assert read(scene, beside("a", (1, 0))) == "b" and read(scene, beside("a", (-1, 0))) is None
    assert read(scene, beside("b", (1, 0))) is None
    assert read(scene, toward("a", "c", 1)) == 1 and read(scene, toward("c", "a", 1)) == -1
    assert read(scene, toward("a", "c", 0)) == 0 and read(scene, toward("a", "b", 0)) is None


def test_the_pool_does_not_grow_with_the_scene() -> None:
    probes = pool(("a", "b", "c"), 1, 2)
    assert len(probes) == len(set(probes)) == 3 * 8 + 2 * 6


def test_the_turns_of_a_pool_are_its_axis_maps() -> None:
    probes = pool(("a", "b"), 1, 2)
    found = turns(probes, 2)
    assert len(found) == 8 and found[0] == tuple(range(len(probes)))
    right = probes.index(beside("a", (1, 0)))
    assert {probes[turn[right]] for turn in found} == {beside("a", step) for step in ((1, 0), (-1, 0), (0, 1), (0, -1))}
    along = probes.index(toward("a", "b", 0))
    assert {probes[turn[along]] for turn in found} == {toward("a", "b", 0), toward("b", "a", 0), toward("a", "b", 1),
                                                       toward("b", "a", 1)}


def test_a_learner_takes_up_the_offset_from_the_value_the_target_follows() -> None:
    """A marker stands anywhere among two kinds of cell; a scene is good when the cell to its right is of one kind."""
    rng, inquiry = Random(4), Inquiry(pool(("marker", "plain", "odd"), 1, 2), read, largest=2)
    for _ in range(120):
        cells = {(x, y): rng.choice(("plain", "odd")) for x in range(6) for y in range(6)}
        cells[rng.randrange(5), rng.randrange(6)] = "marker"
        scene = Scene(cells)
        inquiry.judge(scene, "take", read(scene, beside("marker", (1, 0))) == "odd")
    assert inquiry.looking_at == (beside("marker", (1, 0)),)
    fresh = {(x, y): "plain" for x in range(6) for y in range(6)} | {(2, 2): "marker", (3, 2): "odd"}
    good, bad = inquiry.votes(Scene(fresh), "take")
    assert good > bad


def test_a_scene_moved_as_a_whole_reads_the_same() -> None:
    """Every probe placed by an anchor reads the same wherever the scene lies (THEORY 54.12)."""
    rng, probes = Random(2), pool(("marker", "mark", "plain", "odd"), 2, 2)
    places = [(x, y) for x in range(7) for y in range(7)]
    for _ in range(20):
        cells = {place: rng.choice(("plain", "odd")) for place in places}
        cells.update(zip(rng.sample(places, 2), ("marker", "mark"), strict=True))
        move = (rng.randrange(-9, 10), rng.randrange(-9, 10))
        moved = Scene({(x + move[0], y + move[1]): value for (x, y), value in cells.items()})
        scene = Scene(cells)
        assert read(scene, toward("marker", "mark", 0)) is not None
        assert [read(scene, probe) for probe in probes] == [read(moved, probe) for probe in probes]


@pytest.mark.parametrize("seed", range(60))
def test_places_and_readings_are_those_of_the_reference(seed: int) -> None:
    """Random scenes of up to three axes, some at the ends of the numbers a position may be: the same places, and what
    the native reader gives for each probe is what ``read`` gives."""
    drawn = Random(seed)
    axes, side = drawn.choice([(1, 9), (2, 6), (3, 4)])
    home = [drawn.choice([0, -5, 2**62, -2**63, 2**63 - side]) for _ in range(axes)]
    values: list[Hashable] = ["a", (0, 1), 2]
    cells = {tuple(corner + step for corner, step in zip(home, steps, strict=True)): drawn.choice(values)
             for steps in product(range(side), repeat=axes) if drawn.random() < 0.7}
    low = [drawn.randrange(side) for _ in range(axes)]
    block = product(*(range(start, drawn.randrange(start, side) + 1) for start in low))
    cells |= {tuple(corner + step for corner, step in zip(home, steps, strict=True)): "block" for steps in block}
    kinds = [*dict.fromkeys(cells.values()), "unseen"]
    scene, expected = Scene(cells), reference_anchors(cells)
    assert [scene.where(kind) for kind in kinds] == [expected.get(kind) for kind in kinds]

    probes = [at(tuple(min(corner + drawn.randrange(side + 1), 2**63 - 1) for corner in home)) for _ in range(5)]
    probes += [beside(drawn.choice(kinds), tuple(drawn.randrange(-2, 3) for _ in range(axes))) for _ in range(9)]
    probes += [toward(drawn.choice(kinds), drawn.choice(kinds), drawn.randrange(axes)) for _ in range(9)]
    rows = {"at": lambda probe: (0, 0, 0, 0, *probe[1]),
            "beside": lambda probe: (1, kinds.index(probe[1]), 0, 0, *probe[2]),
            "toward": lambda probe: (2, kinds.index(probe[1]), kinds.index(probe[2]), probe[3], *[0] * axes)}
    kernel = native.load("anchors")
    codes = kernel.readings(axes, [step for position in cells for step in position], [kinds.index(value) for value in cells.values()],
                            [number for probe in probes for number in rows[str(probe[0])](probe)])
    readings = [read(scene, probe) for probe in probes]
    assert codes == [0 if held is None else held + 2 if probe[0] == "toward" else kinds.index(held) + 1
                     for probe, held in zip(probes, readings, strict=True)]


def test_a_scene_may_be_empty_and_its_positions_have_the_same_axes() -> None:
    assert Scene({}).where("a") is None and Scene({(): "a"}).where("a") == ()
    with pytest.raises(ValueError):
        Scene({(0, 0): "a", (1,): "a"}).where("a")


def test_pools_and_their_turns_are_those_of_the_reference() -> None:
    for seed in range(300):
        rng = Random(seed)
        dimensions, reach = rng.randrange(4), rng.randrange(-1, 2)
        values = rng.sample(["a", 1, None, ("b",)], rng.randrange(4))
        probes = pool(values, reach, dimensions)
        assert probes == reference_pool(values, reach, dimensions)
        some = rng.sample(probes, min(len(probes), rng.randrange(12)))
        some += [at(tuple(rng.randrange(-2, 3) for _ in range(dimensions))) for _ in range(rng.randrange(3))]
        some += rng.choices(some, k=2) if some and seed % 3 == 0 else []
        assert turns(some, dimensions) == reference_turns(some, dimensions)


def test_turns_are_found_for_at_most_six_axes_and_for_probes_that_fit() -> None:
    assert len(turns(pool("ab", 0, 6), 6)) == 2 ** 6 * 720
    with pytest.raises(ValueError, match="at most 6 axes"):
        turns(pool("ab", 0, 7), 7)
    with pytest.raises(ValueError, match="at most 6 axes"):
        pool("ab", 1 << 40, 2)
    for wrong in (beside("a", (1,)), toward("a", "b", 2), ("near", "a"), beside("a", (1 << 70, 0)), beside("a", (-(1 << 63), 0))):
        with pytest.raises(ValueError, match="fit the number of axes"):
            turns([wrong], 2)
