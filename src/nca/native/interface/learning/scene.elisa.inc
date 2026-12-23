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

`scene_pool` writes the probes that `kinds` values place in any scene: every offset within `reach` of each value but its
own place, and the way from every value to every other along every axis. `scene_turns` writes for each turn that carries
a pool onto itself, a row, the place of the probe that stands in each one's place, as `inquiry_open` takes it; turns
that move nothing come first. `size` receives how many numbers there are. Where `probes` or `turns` has another
length the call answers 21 and writes `size` alone. More than 6 axes for turns, whose number grows as 2^d * d!, or
more than 134,217,728 numbers are refused with 88.
"""
include "../../learning/anchor_pools.elisa.inc"

module SceneInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 21
        const Large: i32 = 88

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

        def told(found: view[i64], output: mutable view[i64], size: mutable view[i64]) -> i32 can[Abort.Panic]:
            size[0] <- found.len.i64()
            Small if found.len != output.len else copied(found, output)

        def refused(reason: PoolError) -> i32:
            Large if reason == PoolError.TooLarge else Shape

    public:
        def pool(kinds: i64, reach: i64, axes: i64, probes: mutable view[i64], size: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if kinds < 0 or axes < 0 or size.len != 1
            catch AnchorPools::pool(kinds.usize(), reach, axes.usize()):
                rows: told(rows[:], probes, size)
                error reason: refused(reason)

        def turns(axes: i64, probes: view[i64], turns: mutable view[i64], size: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if axes < 0 or size.len != 1
            catch AnchorPools::turns(probes, axes.usize()):
                found: told(found[:], turns, size)
                error reason: refused(reason)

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
export fn elisa_agent_scene_pool(kinds: i64, reach: i64, axes: i64, probes: mutable view[i64], size: mutable view[i64]) -> i32 = SceneInterface::pool
export fn elisa_agent_scene_turns(axes: i64, probes: view[i64], turns: mutable view[i64], size: mutable view[i64]) -> i32 = SceneInterface::turns
