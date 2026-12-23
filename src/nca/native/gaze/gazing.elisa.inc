"""
Looking at a frame within a budget (THEORY §54.7).

A frame's looks go first to the blocks remembered: each is looked for where it would be had it moved as it last did, or as
far along other axes or the other way, then where it was, and then in the ring around that place. Blocks found before and
not in this frame are then looked for at the positions of which their grid must hold one. The rest are scattered in the
scene's order, which carries on from frame to frame. A value met is followed back along each axis to its least corner.
"""
include "./memory.elisa.inc"

effect LookCaller:
    # The number of the value at a position, or -1 for nothing there. A value not seen before gets the next number, and
    # anything less than -1 ends the frame.
    def look(position: view[i64]) -> i64

struct GazeRule:
    # The looks that a frame has, and those of them that are for finding things.
    budget: i64
    spare: i64
    # The share of the budget that is scattered while nothing is missing.
    idle: f64

error LookingEnd:
    # The frame's looks for finding things are used up.
    Spent
    Stopped

# What became of a guess where a remembered block is now.
const enum Guess of i64:
    Elsewhere = 0
    Found = 1
    # It is there, and runs too far to be looked for again.
    Endless = 2

# One entry for each axis, but for the grid, which has two.
struct GazePlacing:
    # The position looked at, the corner found last, where the block looked for was, and which axes its last move is
    # turned to.
    at: mutable darray[i64]
    corner: mutable darray[i64]
    was: mutable darray[i64]
    turn: mutable darray[i64]
    grid: mutable darray[i64]

struct GazeWork:
    rule: GazeRule
    memory: mutable GazeMemory
    frame: mutable GazeFrame
    place: mutable GazePlacing
    # Lattices that the scene has not kept.
    lattices: mutable GridRows

module Gazing:
    private:
        # The value at the position that is looked at. Looks beyond the budget, which more spare ones allow, show nothing.
        def see(work: mutable GazeWork&) -> i64 error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            seen: i64 = WordTables::find(&work.frame.seen, work.place.at[:])
            work.frame.values[seen] if seen >= 0 else try look_first(work)

        def look_first(work: mutable GazeWork&) -> i64 error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            raise LookingEnd.Spent if work.frame.looks >= work.rule.spare
            return -1 if work.frame.looks >= work.rule.budget
            work.frame.looks <- work.frame.looks + 1
            value: i64 = LookCaller.look(work.place.at[:])
            raise LookingEnd.Stopped if value < -1 or value > GazeMemories::count(&work.memory)
            GazeMemories::widen(&work.memory) if value == GazeMemories::count(&work.memory)
            WordTables::append(&work.frame.seen, work.place.at[:])
            work.frame.values.push(value)
            value

        # Goes back along an axis to where a value begins, and tells whether that is within the reach.
        def go_back(work: mutable GazeWork&, value: i64, axis: usize, reach: i64) -> bool error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for _ in 0..=reach |work|:
                work.place.at[axis] <- work.place.at[axis] - 1
                if (try see(work)) != value:
                    work.place.at[axis] <- work.place.at[axis] + 1
                    return true
            false

        # Finds the least corner of the run of a value through the position looked at, if it does not run past the reach.
        def find_corner(work: mutable GazeWork&, value: i64, reach: i64) -> bool error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for axis in 0..<work.memory.axes |work|:
                return false if not try go_back(work, value, axis, reach)
            for axis in 0..<work.memory.axes |work|:
                work.place.corner[axis] <- work.place.at[axis]
            true

        # How far a value runs from its corner along an axis.
        def run(work: mutable GazeWork&, value: i64, axis: usize, reach: i64) -> i64 error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for other in 0..<work.memory.axes |work|:
                work.place.at[other] <- work.place.corner[other]
            while length <= reach and (try see(work)) == value |work, length: i64 = 0| -> length:
                work.place.at[axis] <- work.place.at[axis] + 1
                length <- length + 1

        # Notes what divides the displacements so far of the block at the corner found and, once, its side.
        def measure(work: mutable GazeWork&, value: i64, reach: i64) -> void error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for axis in 0..<work.memory.axes |work|:
                cell: usize = value.usize() * work.memory.axes + axis
                work.memory.places.origins[cell] <- work.memory.places.origins[cell] if work.memory.marks.strode[value] else work.place.corner[axis]
                work.memory.places.strides[cell] <- divisor(work.memory.places.strides[cell], (work.place.corner[axis] - work.memory.places.origins[cell]).abs())
            work.memory.marks.strode[value] <- true
            work.memory.marks.doubted[value] <- false
            return if work.memory.sides[value] > 0
            GazeMemories::add_side(&work.memory, value, try shortest_run(work, value, reach))

        def shortest_run(work: mutable GazeWork&, value: i64, reach: i64) -> i64 error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for axis in 0..<work.memory.axes |work, side: i64 = reach + 1| -> side:
                side <- min(side, try run(work, value, axis, reach))

        def divisor(left: i64, right: i64) -> i64 can[Abort.Panic]:
            while rest != 0 |great: i64 = left, rest: i64 = right| -> great:
                over: i64 = great % rest
                great <- rest
                rest <- over

        # Gives a value up: it is no single block, or runs too far.
        def ignore(memory: mutable GazeMemory&, value: i64) -> void can[Memory.Allocate, Abort.Panic]:
            memory.marks.ignored[value] <- true
            _ = |memory|
                leave(&memory.found, value) if memory.marks.known[value]
            memory.marks.known[value] <- false

        # Takes a value out of a list and keeps the order of the others.
        def leave(values: mutable darray[i64]&, value: i64) -> void can[Memory.Allocate, Abort.Panic]:
            kept: usize =
                for place in 0..<values.count |values, kept: usize = 0| -> kept:
                    continue if values[place] == value
                    values[kept] <- values[place]
                    kept <- kept + 1
            values.resize(kept)

        # Takes the block at the corner found as this frame's place of its value.
        def know(memory: mutable GazeMemory&, corner: view[i64], value: i64) -> void can[Memory.Allocate, Abort.Panic]:
            memory.found.push(value) if not memory.marks.known[value]
            memory.marks.known[value] <- true
            for axis, coordinate in corner.enumerate() |memory|:
                memory.places.corners[value.usize() * memory.axes + axis] <- coordinate

        def elsewhere(work: GazeWork&, value: i64) -> bool can[Abort.Panic]:
            work.memory.marks.known[value] and any axis in 0..<work.memory.axes where work.memory.places.corners[value.usize() * work.memory.axes + axis] != work.place.corner[axis]

        # Looks at the position and follows a value found there to its block.
        def meet(work: mutable GazeWork&, reach: i64) -> void error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            value: i64 = try see(work)
            return if value < 0 or work.memory.marks.ignored[value]
            single: bool = try find_corner(work, value, reach)
            if not single or elsewhere(work, value):
                ignore(&work.memory, value)
            else:
                know(&work.memory, work.place.corner[:], value)
                work.memory.marks.anchored[value] <- true
                try measure(work, value, reach)

        def meet_numbered(work: mutable GazeWork&, scene: GazeScene&, number: i64) -> void error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for axis in 0..<work.memory.axes |work|:
                work.place.at[axis] <- GazeScenes::coordinate(scene, number, axis)
            try meet(work, scene.reach)

        # Looks where a remembered block would be, once the position is set.
        def guess(work: mutable GazeWork&, value: i64, reach: i64) -> Guess error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            return Guess.Elsewhere if (try see(work)) != value
            return Guess.Found if try find_corner(work, value, reach)
            ignore(&work.memory, value)
            Guess.Endless

        # Guesses that a block moved as it last did, or as far along other axes, or each time the other way.
        def guess_moved(work: mutable GazeWork&, value: i64, reach: i64) -> Guess error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            axes: usize = work.memory.axes
            return Guess.Elsewhere if not work.memory.marks.moving[value] or not any axis in 0..<axes where work.memory.places.moves[value.usize() * axes + axis] != 0
            for axis in 0..<axes |work|:
                work.place.turn[axis] <- axis.i64()
            while turning |work, turning: bool = true| -> Guess.Elsewhere:
                for way in 0..<2 |work|:
                    for axis in 0..<axes |work|:
                        work.place.at[axis] <- work.place.was[axis] + (1 - 2 * way) * work.memory.places.moves[value.usize() * axes + work.place.turn[axis].usize()]
                    guessed: Guess = try guess(work, value, reach)
                    return guessed if guessed != Guess.Elsewhere
                turning <- turn_on(&work.place.turn)

        # The next order of the axes, by which orders are listed as words are. Tells whether there was one.
        def turn_on(turn: mutable darray[i64]&) -> bool can[Abort.Panic]:
            last: i64 = (place.i64() if turn[place] < turn[place + 1] else last for place in 0..<turn.count - 1 with last: i64 = -1)
            return false if last < 0
            exchange(turn, last.usize(), (place if turn[place] > turn[last] else other for place in last.usize() + 1..<turn.count with other: usize = 0))
            for step in 0..<(turn.count - last.usize() - 1) / 2 |turn| -> true:
                exchange(turn, last.usize() + 1 + step, turn.count - 1 - step)

        def exchange(turn: mutable darray[i64]&, left: usize, right: usize) -> void can[Abort.Panic]:
            kept: i64 = turn[left]
            turn[left] <- turn[right]
            turn[right] <- kept

        # Looks for a remembered block near the place where it was.
        def look_again(work: mutable GazeWork&, scene: GazeScene&, value: i64) -> Guess error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for axis in 0..<work.memory.axes |work|:
                work.place.was[axis] <- work.memory.places.corners[value.usize() * work.memory.axes + axis]
            moved: Guess = try guess_moved(work, value, scene.reach)
            moved if moved != Guess.Elsewhere else try guess_near(work, scene, value)

        # Guesses that a block did not move, or by how much a step of the ring says.
        def guess_near(work: mutable GazeWork&, scene: GazeScene&, value: i64) -> Guess error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for axis in 0..<work.memory.axes |work|:
                work.place.at[axis] <- work.place.was[axis]
            stayed: Guess = try guess(work, value, scene.reach)
            stayed if stayed != Guess.Elsewhere else try guess_ring(work, scene, value)

        def guess_ring(work: mutable GazeWork&, scene: GazeScene&, value: i64) -> Guess error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            GazeMemories::write_grid(&work.memory, value.usize(), work.place.grid[:])
            ring: i64 = GazeScenes::found(&scene.rings, work.place.grid[:])
            raise LookingEnd.Stopped if ring < 0
            for step in 0..<Rows::size(&scene.rings.rows, ring) / work.memory.axes.i64() |work| -> Guess.Elsewhere:
                for axis in 0..<work.memory.axes |work|:
                    work.place.at[axis] <- work.place.was[axis] + Rows::at(&scene.rings.rows, ring, step * work.memory.axes.i64() + axis.i64())
                near: Guess = try guess(work, value, scene.reach)
                return near if near != Guess.Elsewhere

        # Finds the blocks remembered from the last frame.
        def remember(work: mutable GazeWork&, scene: GazeScene&, remembered: view[i64]) -> void error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for value in remembered |work|:
                if (try look_again(work, scene, value)) == Guess.Found:
                    try measure(work, value, scene.reach)
                    for axis in 0..<work.memory.axes |work|:
                        work.memory.places.moves[value.usize() * work.memory.axes + axis] <- work.place.corner[axis] - work.place.was[axis]
                    work.memory.marks.moving[value] <- true
                    know(&work.memory, work.place.corner[:], value)
                else:
                    work.memory.marks.moving[value] <- false

        # Finds the row of the lattice of the grid at hand: the scene's from 0 on, or -1 - r for the frame's own row r.
        def lattice(work: mutable GazeWork&, scene: GazeScene&) -> i64 can[Memory.Allocate, Abort.Panic]:
            kept: i64 = GazeScenes::found(&scene.lattices, work.place.grid[:])
            kept if kept >= 0 else own_lattice(work, scene)

        def own_lattice(work: mutable GazeWork&, scene: GazeScene&) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ = |work|
                if GazeScenes::found(&work.lattices, work.place.grid[:]) < 0:
                    region marks_scope:
                        marks: darray[i64] = GazeScenes::lattice(scene, work.place.grid[:])
                        GazeScenes::keep(&work.lattices, work.place.grid[:], marks[:])
            -1 - GazeScenes::found(&work.lattices, work.place.grid[:])

        def marked(work: GazeWork&, scene: GazeScene&, row: i64, place: i64) -> i64 can[Abort.Panic]:
            Rows::at(&scene.lattices.rows, row, place) if row >= 0 else Rows::at(&work.lattices.rows, -1 - row, place)

        # Looks on at the positions marked for a value, and tells whether all of them were passed without finding it.
        def go_through(work: mutable GazeWork&, scene: GazeScene&, value: i64) -> bool error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            GazeMemories::write_grid(&work.memory, value.usize(), work.place.grid[:])
            try go_along(work, scene, value, lattice(work, scene))

        def go_along(work: mutable GazeWork&, scene: GazeScene&, value: i64, row: i64) -> bool error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            length: i64 = Rows::size(&scene.lattices.rows, row) if row >= 0 else Rows::size(&work.lattices.rows, -1 - row)
            for _ in 0..<length |work|:
                return false if not GazeMemories::missing(&work.memory, value.usize())
                try meet_numbered(work, scene, marked(work, scene, row, work.memory.counts.swept % length))
                work.memory.counts.swept <- work.memory.counts.swept + 1
                work.memory.passed[value] <- work.memory.passed[value] + 1
            GazeMemories::missing(&work.memory, value.usize()) and work.memory.passed[value] >= length

        # Whether the grid at hand has a value's side as its step along every axis.
        def plain(work: GazeWork&, value: i64) -> bool can[Abort.Panic]:
            not any axis in 0..<work.memory.axes where work.place.grid[2 * axis] != work.memory.sides[value] or work.place.grid[2 * axis + 1] != 0

        # Looks for each missing block of known side at the positions of which it must hold one.
        def sweep(work: mutable GazeWork&, scene: GazeScene&) -> void error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            for value in 0..<work.memory.sides.count |work|:
                work.memory.passed[value] <- 0 if not GazeMemories::missing(&work.memory, value)
            wanted: darray[i64] = [value for value in work.memory.sided if GazeMemories::missing(&work.memory, value.usize())]
            for value in wanted |work|:
                while work.memory.sides[value] > 0 and try go_through(work, scene, value) |work|:
                    work.memory.passed[value] <- 0
                    GazeMemories::write_grid(&work.memory, value.usize(), work.place.grid[:])
                    if plain(work, value):
                        work.memory.sides[value] <- 0
                        leave(&work.memory.sided, value)
                    work.memory.marks.doubted[value] <- true

        # Scatters looks in the scene's order, from where the last frame ended: fewer once nothing is missing.
        def scatter(work: mutable GazeWork&, scene: GazeScene&) -> void error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            every: i64 = scene.order.count.i64()
            settled: bool = work.memory.counts.scattered >= every and not any value in 0..<work.memory.sides.count where GazeMemories::missing(&work.memory, value)
            for _ in 0..<((work.rule.idle * work.rule.budget.f64()).i64() if settled else every) |work|:
                number: i64 = scene.order[work.memory.counts.cursor]
                work.memory.counts.cursor <- (work.memory.counts.cursor + 1) % every
                work.memory.counts.scattered <- work.memory.counts.scattered + 1
                try meet_numbered(work, scene, number)

        def find_all(work: mutable GazeWork&, scene: GazeScene&, remembered: view[i64]) -> void error[LookingEnd] can[LookCaller, Memory.Allocate, Abort.Panic]:
            try remember(work, scene, remembered)
            try sweep(work, scene)
            try scatter(work, scene)

        # Finds what the looks allow, and tells whether they were used up.
        def used_up(work: mutable GazeWork&, scene: GazeScene&, remembered: view[i64]) -> bool error[GazeError] can[LookCaller, Memory.Allocate, Abort.Panic]:
            catch find_all(work, scene, remembered):
                _: false
                error reason:
                    raise GazeError.Stopped if reason == LookingEnd.Stopped
                    true

        def begin(memory: mutable GazeMemory&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            remembered: darray[i64] = memory.found[:].clone()
            for value in remembered |memory|:
                memory.marks.known[value] <- false
            memory.found.resize(0)
            remembered

        def opened(memory: GazeMemory&, rule: GazeRule) -> GazeWork can[Memory.Allocate]:
            place: GazePlacing = GazePlacing{at: [0 for _ in 0..<memory.axes], corner: [0 for _ in 0..<memory.axes], was: [0 for _ in 0..<memory.axes], turn: [0 for _ in 0..<memory.axes], grid: [0 for _ in 0..<2 * memory.axes]}
            GazeWork{rule: rule, memory: GazeMemories::copied(memory), frame: GazeMemories::no_frame(), place: place, lattices: GazeScenes::no_grids()}

    public:
        # Makes the rings and lattices that the next frame may need, so that they are made once.
        def prepare(scene: mutable GazeScene&, memory: GazeMemory&) -> void error[GazeError] can[Memory.Allocate, Abort.Panic]:
            raise GazeError.Malformed if scene.shape.count != memory.axes
            for value in 0..<memory.sides.count |scene|:
                continue if not memory.marks.anchored[value] or memory.marks.ignored[value]
                GazeMemories::write_grid(memory, value, scene.grid[:])
                if memory.marks.known[value]:
                    raise GazeError.Malformed if not GazeScenes::fits(scene)
                    GazeScenes::add_ring(scene)
                elif memory.sides[value] > 0:
                    GazeScenes::add_lattice(scene)

        # Looks at a new frame, and gives what it showed with what is remembered from then on.
        def look(scene: GazeScene&, memory: GazeMemory&, rule: GazeRule) -> Gazed error[GazeError] can[LookCaller, Memory.Allocate, Abort.Panic]:
            raise GazeError.Malformed if memory.counts.cursor >= scene.order.count.i64()
            raise GazeError.Malformed if scene.shape.count != memory.axes or rule.budget < 0 or not (rule.idle >= 0.0 and rule.idle <= 1.0)
            work: mutable GazeWork = opened(memory, rule)
            _ = |work|
                remembered: darray[i64] = begin(&work.memory)
                if try used_up(&work, scene, remembered[:]):
                    for value in remembered |work|:
                        work.memory.marks.moving[value] <- work.memory.marks.moving[value] and work.memory.marks.known[value]
            work.memory.counts.frames <- work.memory.counts.frames + 1
            GazeMemories::finished(&work.memory, &work.frame)
