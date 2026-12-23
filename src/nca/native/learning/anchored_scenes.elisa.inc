"""
Scenes read from the places their values mark (THEORY §54.6).

A scene is values at positions, each position a number along every axis. A value whose positions fill the box around
them marks a place, an anchor: the box's least corner. A probe reads the value at a fixed position, the value at an
offset from an anchor, or which way one anchor lies from another along an axis. It reads nothing where an anchor it
needs is absent or fills no box, or where the position is outside the scene.

Values are numbers of the caller's, from zero, so that a reading is one number too: 0 for nothing, one more than the
value read, and 1, 2 or 3 for behind, level and ahead. A probe is a row: its kind, the value it reads from, the value it
reads towards, the axis it reads along, and then its position or offset. What a kind does not use is 0.
"""
include "std:collections.elisa"
include "../planning_parts/word_table.elisa.inc"

error SceneError:
    # The positions are not one row for each value, two of them are the same, or a probe is not one.
    Shape

# A scene as it is given: the positions row by row, and the value at each.
struct GivenScene:
    axes: usize
    positions: view[i64]
    values: view[i64]

# For each value whether it marks a place, and the least corners row by row, zeros where it does not.
struct SceneAnchors:
    marks: darray[bool]
    corners: darray[i64]

module SceneProbes:
    public:
        const At: i64 = 0
        const Beside: i64 = 1
        const Toward: i64 = 2
        # The numbers of a row before its position or offset.
        const Head: usize = 4

module AnchoredScenes:
    private:
        const Highest: i64 = 9223372036854775807

        # The box around the positions of each value, and how many there are.
        struct Boxes:
            counts: darray[i64]
            least: darray[i64]
            most: darray[i64]

        def whole(scene: GivenScene&) -> bool:
            scene.positions.len == scene.values.len * scene.axes and all value in scene.values where value >= 0

        def boxed(scene: GivenScene&, kinds: usize) -> Boxes can[Memory.Allocate, Abort.Panic]:
            for cell, value in scene.values.enumerate() |counts: darray[i64] = [0 for _ in 0..<kinds], least: darray[i64] = [0 for _ in 0..<kinds * scene.axes], most: darray[i64] = [0 for _ in 0..<kinds * scene.axes]| -> Boxes{counts: counts, least: least, most: most}:
                for axis in 0..<scene.axes |least, most|:
                    place: usize = value.usize() * scene.axes + axis
                    position: i64 = scene.positions[cell * scene.axes + axis]
                    least[place] <- position if counts[value.usize()] == 0 or position < least[place] else least[place]
                    most[place] <- position if counts[value.usize()] == 0 or position > most[place] else most[place]
                counts[value.usize()] <- counts[value.usize()] + 1

        # Whether a value stands at every position of its box, which has no more places than it has positions.
        def solid(boxes: Boxes&, value: usize, axes: usize) -> bool can[Abort.Panic]:
            for axis in 0..<axes |left: i64 = boxes.counts[value], even: bool = boxes.counts[value] > 0| -> even and left == 1:
                span: u64 = boxes.most[value * axes + axis].u64() - boxes.least[value * axes + axis].u64()
                even <- span < left.u64() and left % (span.i64() + 1) == 0
                break if not even
                left <- left / (span.i64() + 1)

        def kinds_in(values: view[i64]) -> usize:
            (value + 1 if value >= high else high for value in values with high: i64 = 0).usize()

        # The positions by the number of their cell.
        def cells_of(scene: GivenScene&) -> WordTable error[SceneError] can[Memory.Allocate, Abort.Panic]:
            for cell in 0..<scene.values.len |cells: WordTable = WordTables::empty()| -> cells:
                raise SceneError.Shape if WordTables::intern(&cells, scene.positions[cell * scene.axes:(cell + 1) * scene.axes]) != cell.i64()

        def row_of[@held](scene: GivenScene&, probes: view[i64] @held, row: usize) -> view[i64] @held can[Abort.Panic]:
            probes[row * (SceneProbes::Head + scene.axes):(row + 1) * (SceneProbes::Head + scene.axes)]

        def is_marked(found: SceneAnchors&, value: i64) -> bool can[Abort.Panic]:
            value.usize() < found.marks.count and found.marks[value.usize()]

        def value_at(scene: GivenScene&, cells: WordTable&, position: view[i64]) -> i64 can[Abort.Panic]:
            cell: i64 = WordTables::find(cells, position)
            scene.values[cell.usize()] + 1 if cell >= 0 else 0

        # Whether a position and a step from it add up to one that can be written.
        def reaches(position: i64, step: i64) -> bool:
            position <= Highest - step if step >= 0 else position >= -Highest - 1 - step

        def beside(scene: GivenScene&, found: SceneAnchors&, cells: WordTable&, value: usize, offset: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            return 0 if any axis in 0..<scene.axes where not reaches(found.corners[value * scene.axes + axis], offset[axis])
            position: darray[i64] = [found.corners[value * scene.axes + axis] + step for axis, step in offset.enumerate()]
            value_at(scene, cells, position[:])

        def toward(origin: i64, goal: i64) -> i64:
            3 if goal > origin else (1 if goal < origin else 2)

        def reading(scene: GivenScene&, found: SceneAnchors&, cells: WordTable&, row: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            if row[0] == SceneProbes::At:
                value_at(scene, cells, row[SceneProbes::Head:])
            elif not is_marked(found, row[1]):
                0
            elif row[0] == SceneProbes::Beside:
                beside(scene, found, cells, row[1].usize(), row[SceneProbes::Head:])
            elif is_marked(found, row[2]):
                toward(found.corners[row[1].usize() * scene.axes + row[3].usize()], found.corners[row[2].usize() * scene.axes + row[3].usize()])
            else:
                0

    public:
        # Whether a row is a probe of a scene with so many axes.
        def is_probe(row: view[i64], axes: usize) -> bool can[Abort.Panic]:
            row[0] == SceneProbes::At or (row[0] == SceneProbes::Beside and row[1] >= 0) or (row[0] == SceneProbes::Toward and row[1] >= 0 and row[2] >= 0 and row[3] >= 0 and row[3].usize() < axes)

        # Where each of `kinds` values lies. The positions of a scene are taken to differ.
        def anchors(scene: GivenScene&, kinds: usize) -> SceneAnchors error[SceneError] can[Memory.Allocate, Abort.Panic]:
            raise SceneError.Shape if not whole(scene) or any value in scene.values where value.usize() >= kinds
            boxes: Boxes = boxed(scene, kinds)
            marks: darray[bool] = [solid(boxes, value, scene.axes) for value in 0..<kinds]
            SceneAnchors{marks: marks, corners: [corner if marks[place / scene.axes] else 0 for place, corner in boxes.least.enumerate()]}

        # What each probe reads.
        def read(scene: GivenScene&, probes: view[i64]) -> darray[i64] error[SceneError] can[Memory.Allocate, Abort.Panic]:
            raise SceneError.Shape if probes.len % (SceneProbes::Head + scene.axes) != 0
            found: SceneAnchors = try anchors(scene, kinds_in(scene.values))
            cells: WordTable = try cells_of(scene)
            rows: usize = probes.len / (SceneProbes::Head + scene.axes)
            raise SceneError.Shape if any row in 0..<rows where not is_probe(row_of(scene, probes, row), scene.axes)
            [reading(scene, found, cells, row_of(scene, probes, row)) for row in 0..<rows]
