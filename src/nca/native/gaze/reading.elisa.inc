"""Reading what a gaze remembers and what a frame has shown, and noting looks that the caller makes itself."""
include "./gazing.elisa.inc"

module GazeReading:
    private:
        def number(frame: GazeFrame&, scene: GazeScene&, position: i64, at: mutable view[i64]) -> i64 can[Abort.Panic]:
            for axis in 0..<at.len |at|:
                at[axis] <- GazeScenes::coordinate(scene, position, axis)
            WordTables::find(&frame.seen, at)

        def wanted(memory: GazeMemory&, value: usize, kind: i64) -> bool can[Abort.Panic]:
            match kind:
                1: memory.marks.moving[value]
                2: memory.marks.strode[value]
                4: memory.marks.anchored[value]
                _: memory.marks.ignored[value]

        def write(row: mutable darray[i64]&, memory: GazeMemory&, value: i64, places: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            row.extend(places[value.usize() * memory.axes:(value.usize() + 1) * memory.axes])

    public:
        # Rows that begin with a value: 0 its place, 1 how it moved, 2 its first corner and its strides, 3 its side, and
        # with nothing more 4 those found before and 5 those given up.
        def rows(memory: GazeMemory&, kind: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            values: darray[i64] =
                if kind == 0:
                    memory.found[:].clone()
                elif kind == 3:
                    memory.sided[:].clone()
                else:
                    [value.i64() for value in 0..<memory.sides.count if wanted(memory, value, kind)]
            for value in values |rows: darray[i64] = []| -> rows:
                rows.push(value)
                write(&rows, memory, value, memory.places.corners[:]) if kind == 0
                write(&rows, memory, value, memory.places.moves[:]) if kind == 1
                write(&rows, memory, value, memory.places.origins[:]) if kind == 2
                write(&rows, memory, value, memory.places.strides[:]) if kind == 2
                rows.push(memory.sides[value]) if kind == 3

        def seen(frame: GazeFrame&, position: view[i64]) -> i64 can[Abort.Panic]:
            place: i64 = WordTables::find(&frame.seen, position)
            frame.values[place] if place >= 0 else -2

        def note(frame: mutable GazeFrame&, position: view[i64], value: i64, studied: bool) -> void can[Memory.Allocate, Abort.Panic]:
            return if WordTables::find(&frame.seen, position) >= 0
            WordTables::append(&frame.seen, position)
            frame.values.push(value)
            frame.looks <- frame.looks + (0 if studied else 1)
            frame.studied <- frame.studied + (1 if studied else 0)

        def unseen(frame: GazeFrame&, scene: GazeScene&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            at: mutable darray[i64] = [0 for _ in scene.shape]
            for place, position in scene.order.enumerate() |at, places: darray[i64] = []| -> places:
                places.push(place.i64()) if number(frame, scene, position, at[:]) < 0

        # Notes the values at all positions not seen before, in the scene's order.
        def study(frame: mutable GazeFrame&, scene: GazeScene&, values: view[i64]) -> void error[GazeError] can[Memory.Allocate, Abort.Panic]:
            region study_scope:
                places: darray[i64] = unseen(frame, scene)
                raise GazeError.Malformed if places.count != values.len
                at: mutable darray[i64] = [0 for _ in scene.shape]
                for place, value in values.enumerate() |frame, at|:
                    for axis in 0..<at.count |at|:
                        at[axis] <- GazeScenes::coordinate(scene, scene.order[places[place]], axis)
                    note(frame, at[:], value, true)

        # The value at each position of the scene, in its order, -1 for nothing and -2 where it was not looked at.
        def values(frame: GazeFrame&, scene: GazeScene&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            at: mutable darray[i64] = [0 for _ in scene.shape]
            for position in scene.order |at, values: darray[i64] = []| -> values:
                place: i64 = number(frame, scene, position, at[:])
                values.push(frame.values[place] if place >= 0 else -2)
