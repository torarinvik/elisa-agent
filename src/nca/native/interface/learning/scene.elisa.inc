"""
The C interface of reading scenes from the places their values mark (THEORY §54.6).

A scene is values at positions. `positions` holds `axes` numbers for each value of `values`, no position twice, and a
value is a number of the caller's from zero. A value whose positions fill the box around them marks a place, the box's
least corner. `scene_anchors` writes for each of the values from 0 up to as many as `marks` has room for whether it
marks a place, 1 or 0, and in `corners` the place, `axes` numbers for each, zeros where it marks none.

`scene_read` writes in `codes` what each probe reads, a number from zero as an inquiry takes it. A probe is a row of
`probes`: its kind, two values, an axis and then `axes` numbers. Kind 0 reads the value at the position those numbers
give. Kind 1 reads the value at that offset from the place the first value marks. Both read one more than the value.
Kind 2 reads which way the second value's place lies from the first's along the axis: 1 behind, 2 level, 3 ahead. A
code is 0 where a place is not marked or a position is not in the scene. What a kind does not use is 0.
"""
include "../../learning/anchored_scenes.elisa.inc"

module SceneInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def written(found: SceneAnchors&, marks: mutable view[u8], corners: mutable view[i64]) -> i32 can[Abort.Panic]:
            for value, mark in found.marks.enumerate() |marks|:
                marks[value] <- 1 if mark else 0
            for place, corner in found.corners.enumerate() |corners|:
                corners[place] <- corner
            Success

        def copied(read: view[i64], codes: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Shape if read.len != codes.len
            for probe, code in read.enumerate() |codes|:
                codes[probe] <- code
            Success

    public:
        def anchors(axes: i64, positions: view[i64], values: view[i64], marks: mutable view[u8], corners: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if axes < 0 or corners.len != marks.len * axes.usize()
            catch AnchoredScenes::anchors(GivenScene{axes: axes.usize(), positions: positions, values: values}, marks.len):
                found: written(found, marks, corners)
                error _: Shape

        def read(axes: i64, positions: view[i64], values: view[i64], probes: view[i64], codes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if axes < 0
            catch AnchoredScenes::read(GivenScene{axes: axes.usize(), positions: positions, values: values}, probes):
                read: copied(read[:], codes)
                error _: Shape

export fn elisa_agent_scene_anchors(axes: i64, positions: view[i64], values: view[i64], marks: mutable view[u8], corners: mutable view[i64]) -> i32 = SceneInterface::anchors
export fn elisa_agent_scene_read(axes: i64, positions: view[i64], values: view[i64], probes: view[i64], codes: mutable view[i64]) -> i32 = SceneInterface::read
