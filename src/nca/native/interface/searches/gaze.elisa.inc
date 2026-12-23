"""
The C interface of looking at a scene within a budget (THEORY §54.7, `gaze/gazing.elisa.inc`).

`gaze_open` takes the sides of a scene, the order in which looks are scattered over its positions, numbered row by row
from 0, and how far a block may run or move and still be found again. `gaze_frame` looks at a new frame with a budget, of
which `reserve` looks are kept for the caller's own readings, and scatters the share `idle` of it once nothing is missing.
It takes the frame before, or 0 for none, and makes one that has all that is remembered from then on; each is kept until
`gaze_frame_close`. The function is `int64_t look(void *context, const int64_t *position, size_t axes)`. It gives the
number of the value there, or -1 for nothing: a value that neither this frame nor one before it met gets the next number,
from 0 on. It must not unwind. Any other answer ends the frame, which then answers 202 and makes none.

`gaze_get` reads a position of a frame, which takes a look if it was not looked at: it writes -2 where none of the budget
is left. Do so before the next frame is made. `gaze_looks` gives how many looks a frame took, and `gaze_where` where a
value was found in it. `gaze_read` copies what is remembered as rows that begin with a value: for `kind` 0 its place in
the frame, 1 how it moved last, 2 its first corner and its strides, 3 its side, and with nothing more 4 those found before
and 5 those given up. If `rows` is too small it answers 87, and `count` has what is needed.
"""
include "../../gaze/reading.elisa.inc"

module GazeInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        handler static CalledLook(entry: void&, context: uintptr) for LookCaller:
            def look(position: view[i64]) -> i64:
                asked_value(entry, context, position)

        def asked_value(entry: void&, context: uintptr, position: view[i64]) -> i64 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            entry.call_as[fn(uintptr, i64&, usize) -> i64](context, &position[0], position.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def status(reason: GazeError) -> i32:
            match reason:
                GazeError.Malformed: Malformed
                GazeError.Stopped: Stopped

        def scene_at(handle: uintptr) -> mutable GazeScene& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable GazeScene&] can Unsafe.PointerCast

        def frame_at(handle: uintptr) -> mutable Gazed& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable Gazed&] can Unsafe.PointerCast

        def keep_scene(scene: GazeScene, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(GazeScene))
                assert address != 0
                _ =
                    place: mutable GazeScene& = scene_at(address)
                    place[0] <- move scene
                address
            Success

        def keep_frame(frame: Gazed, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(Gazed))
                assert address != 0
                _ =
                    place: mutable Gazed& = frame_at(address)
                    place[0] <- move frame
                address
            Success

        def dropped[T](value: T) -> void can[Memory.Release]:
            destroy value

        def looked(scene: GazeScene&, memory: GazeMemory&, rule: GazeRule, look: void&, context: uintptr) -> Gazed error[GazeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can LookCaller with CalledLook(look, context):
                return try Gazing::look(scene, memory, rule)

        def next(scene: mutable GazeScene&, last: uintptr, rule: GazeRule, look: void&, context: uintptr) -> Gazed error[GazeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if last == 0:
                try looked(scene, &GazeMemories::empty(scene.shape.count), rule, look, context)
            else:
                try Gazing::prepare(scene, &frame_at(last).kept)
                try looked(scene, &frame_at(last).kept, rule, look, context)

        # A look of the caller's own.
        def read(frame: mutable Gazed&, position: view[i64], budget: i64, look: void&, context: uintptr) -> i64 error[GazeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            seen: i64 = GazeReading::seen(&frame.frame, position)
            seen if seen != -2 or frame.frame.looks >= budget else try read_first(frame, position, look, context)

        def read_first(frame: mutable Gazed&, position: view[i64], look: void&, context: uintptr) -> i64 error[GazeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            value: i64 = asked_value(look, context, position)
            raise GazeError.Stopped if value < -1 or value > GazeMemories::count(&frame.kept)
            GazeMemories::widen(&frame.kept) if value == GazeMemories::count(&frame.kept)
            GazeReading::note(&frame.frame, position, value, false)
            value

        def known(frame: Gazed&, value: i64) -> bool can[Abort.Panic]:
            value >= 0 and value < GazeMemories::count(&frame.kept) and frame.kept.marks.known[value]

        def copied(words: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            for place, word in words.enumerate() |output| -> Success:
                output[place] <- word

    public:
        def open(shape: view[i64], order: view[i64], reach: i64, handle: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch GazeScenes::opened(shape, order, reach):
                scene: keep_scene(move scene, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable GazeScene& = scene_at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def close_frame(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable Gazed& = frame_at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def frame(handle: uintptr, last: uintptr, look: uintptr, context: uintptr, budget: i64, reserve: i64, idle: f64, made: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or look == 0 or made.len != 1
            return Malformed if reserve < 0
            catch next(scene_at(handle), last, GazeRule{budget: budget, spare: budget - reserve, idle: idle}, (look.cast[void&] can Unsafe.PointerCast), context):
                shown: keep_frame(move shown, made)
                error reason: status(reason)

        def looks(frame: uintptr, looks: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if frame == 0 or looks.len != 1
            looks[0] <- frame_at(frame).frame.looks
            Success

        def get_value(frame: uintptr, position: view[i64], budget: i64, look: uintptr, context: uintptr, value: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if frame == 0 or look == 0 or value.len != 1 or position.len != frame_at(frame).kept.axes
            catch read(frame_at(frame), position, budget, (look.cast[void&] can Unsafe.PointerCast), context):
                seen:
                    value[0] <- seen
                    Success
                error reason: status(reason)

        def where_is(frame: uintptr, value: i64, corner: mutable view[i64], found: mutable view[u32]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if frame == 0 or found.len != 1 or corner.len != frame_at(frame).kept.axes
            found[0] <- 1 if known(frame_at(frame), value) else 0
            return Success if found[0] == 0
            copied(frame_at(frame).kept.places.corners[value.usize() * corner.len:(value.usize() + 1) * corner.len], corner)

        def read_rows(frame: uintptr, kind: i64, rows: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if frame == 0 or count.len != 1
            return Malformed if kind < 0 or kind > 5
            words: darray[i64] = GazeReading::rows(&frame_at(frame).kept, kind)
            count[0] <- words.count
            Small if rows.len < words.count else copied(words[:], rows)

export fn elisa_agent_gaze_open(shape: view[i64], order: view[i64], reach: i64, gaze: mutable view[uintptr]) -> i32 = GazeInterface::open
export fn elisa_agent_gaze_close(gaze: uintptr) -> void = GazeInterface::close
export fn elisa_agent_gaze_frame(gaze: uintptr, last: uintptr, look: uintptr, context: uintptr, budget: i64, reserve: i64, idle: f64, frame: mutable view[uintptr]) -> i32 = GazeInterface::frame
export fn elisa_agent_gaze_frame_close(frame: uintptr) -> void = GazeInterface::close_frame
export fn elisa_agent_gaze_looks(frame: uintptr, looks: mutable view[i64]) -> i32 = GazeInterface::looks
export fn elisa_agent_gaze_get(frame: uintptr, position: view[i64], budget: i64, look: uintptr, context: uintptr, value: mutable view[i64]) -> i32 = GazeInterface::get_value
export fn elisa_agent_gaze_where(frame: uintptr, value: i64, corner: mutable view[i64], found: mutable view[u32]) -> i32 = GazeInterface::where_is
export fn elisa_agent_gaze_read(frame: uintptr, kind: i64, rows: mutable view[i64], count: mutable view[usize]) -> i32 = GazeInterface::read_rows
