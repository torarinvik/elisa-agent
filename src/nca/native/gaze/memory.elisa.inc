"""
What a gaze remembers from frame to frame, and what one frame has shown (THEORY §54.7).

Values are the caller's numbers from 0 on in the order in which they are first seen. Of each value whose block was found
the side is kept, and as a stride along each axis the greatest step that divides every displacement of its corner so far.
"""
include "./scenes.elisa.inc"

# One entry for each value.
struct GazeMarks:
    # Found as one block, at some time. Not to be looked for again: it is no single block, or runs too far.
    anchored: mutable darray[bool]
    ignored: mutable darray[bool]
    # Found in the last frame.
    known: mutable darray[bool]
    # Its stride is set aside until it is found again, or was never measured.
    doubted: mutable darray[bool]
    strode: mutable darray[bool]
    # How it moved last is known.
    moving: mutable darray[bool]

# One entry for each value and axis: where a block was found last and first, how it moved, and its strides.
struct GazePlaces:
    corners: mutable darray[i64]
    origins: mutable darray[i64]
    moves: mutable darray[i64]
    strides: mutable darray[i64]

struct GazeCounts:
    # The place in the order at which the scatter carries on, how many positions it has met, and how many marked ones were
    # looked at for blocks that are missing.
    cursor: mutable i64
    scattered: mutable i64
    swept: mutable i64
    frames: mutable i64
    # The looks of the frames that were closed.
    looks: mutable i64

struct GazeMemory:
    axes: usize
    marks: mutable GazeMarks
    places: mutable GazePlaces
    # A block's side, or 0 where it is not known, and how many marked positions were passed without finding it.
    sides: mutable darray[i64]
    passed: mutable darray[i64]
    # The values with a side in the order in which they were measured, and those known in the order of finding them.
    sided: mutable darray[i64]
    found: mutable darray[i64]
    counts: mutable GazeCounts

# The positions looked at and the value of each, or -1 for nothing.
struct GazeFrame:
    seen: mutable WordTable
    values: mutable darray[i64]
    looks: mutable i64
    studied: mutable i64

struct Gazed:
    memory: owned region
    kept: mutable GazeMemory @memory
    frame: mutable GazeFrame @memory

module GazeMemories:
    private:
        def copied_marks(marks: GazeMarks&) -> GazeMarks can[Memory.Allocate]:
            GazeMarks{anchored: marks.anchored[:].clone(), ignored: marks.ignored[:].clone(), known: marks.known[:].clone(), doubted: marks.doubted[:].clone(), strode: marks.strode[:].clone(), moving: marks.moving[:].clone()}

        def copied_places(places: GazePlaces&) -> GazePlaces can[Memory.Allocate]:
            GazePlaces{corners: places.corners[:].clone(), origins: places.origins[:].clone(), moves: places.moves[:].clone(), strides: places.strides[:].clone()}

        def copied_frame(frame: GazeFrame&) -> GazeFrame can[Memory.Allocate]:
            GazeFrame{seen: WordTable{words: frame.seen.words[:].clone(), starts: frame.seen.starts[:].clone(), hashes: frame.seen.hashes[:].clone(), slots: frame.seen.slots[:].clone()}, values: frame.values[:].clone(), looks: frame.looks, studied: frame.studied}

    public:
        def empty(axes: usize) -> GazeMemory can[Memory.Allocate]:
            marks: GazeMarks = GazeMarks{anchored: [], ignored: [], known: [], doubted: [], strode: [], moving: []}
            GazeMemory{axes: axes, marks: marks, places: GazePlaces{corners: [], origins: [], moves: [], strides: []}, sides: [], passed: [], sided: [], found: [], counts: GazeCounts{cursor: 0, scattered: 0, swept: 0, frames: 0, looks: 0}}

        def no_frame() -> GazeFrame can[Memory.Allocate]:
            GazeFrame{seen: WordTables::empty(), values: [], looks: 0, studied: 0}

        def copied(memory: GazeMemory&) -> GazeMemory can[Memory.Allocate]:
            GazeMemory{axes: memory.axes, marks: copied_marks(&memory.marks), places: copied_places(&memory.places), sides: memory.sides[:].clone(), passed: memory.passed[:].clone(), sided: memory.sided[:].clone(), found: memory.found[:].clone(), counts: memory.counts}

        def finished(memory: GazeMemory&, frame: GazeFrame&) -> Gazed can[Memory.Allocate]:
            region memory_scope(4096)
            Gazed{memory: move memory_scope, kept: copied(memory), frame: copied_frame(frame)}

        def count(memory: GazeMemory&) -> i64:
            memory.sides.count.i64()

        # Makes room for one more value.
        def widen(memory: mutable GazeMemory&) -> void can[Memory.Allocate, Abort.Panic]:
            memory.marks.anchored.push(false)
            memory.marks.ignored.push(false)
            memory.marks.known.push(false)
            memory.marks.doubted.push(false)
            memory.marks.strode.push(false)
            memory.marks.moving.push(false)
            memory.places.corners.extend([0 for _ in 0..<memory.axes])
            memory.places.origins.extend([0 for _ in 0..<memory.axes])
            memory.places.moves.extend([0 for _ in 0..<memory.axes])
            memory.places.strides.extend([0 for _ in 0..<memory.axes])
            memory.sides.push(0)
            memory.passed.push(0)

        # Notes the side of a block that had none.
        def add_side(memory: mutable GazeMemory&, value: i64, side: i64) -> void can[Memory.Allocate, Abort.Panic]:
            memory.sides[value] <- side
            memory.sided.push(value)

        # Whether a value was found before and is not known in this frame.
        def missing(memory: GazeMemory&, value: usize) -> bool can[Abort.Panic]:
            memory.marks.anchored[value] and not memory.marks.ignored[value] and not memory.marks.known[value]

        # Writes a value's grid: along each axis the stride of its block from its first corner if no smaller than its side,
        # and else the side.
        def write_grid(memory: GazeMemory&, value: usize, grid: mutable view[i64]) -> void can[Abort.Panic]:
            side: i64 = max(memory.sides[value], 1)
            strides: bool = memory.marks.strode[value] and not memory.marks.doubted[value]
            for axis in 0..<memory.axes |grid|:
                stride: i64 = memory.places.strides[value * memory.axes + axis] if strides else 0
                origin: i64 = memory.places.origins[value * memory.axes + axis] if strides else 0
                grid[2 * axis] <- max(stride, side)
                grid[2 * axis + 1] <- (origin % stride + stride) % stride if stride >= side else 0
