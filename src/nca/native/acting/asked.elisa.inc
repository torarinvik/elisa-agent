"""
Where moves lead, asked of the caller once for each state and move and then kept (THEORY §90, §92).

States, moves and goals are numbers from 0 on. The caller numbers a state when it first names it. A row is what one
move leads to from one state: the states and their chances, in the caller's order.
"""
include "../planner/rows.elisa.inc"

error ActingError:
    # A number is out of range, or the caller answered what was not asked.
    Malformed
    # The caller could not go on.
    Stopped
    # What a move is worth is not a finite number.
    Unbounded
    # No goal still weighed gives the moves seen a chance.
    Impossible

effect ActingCaller:
    # Writes where a move leads and answers how many states that are, also where they do not fit: it is then asked
    # again with room for them. Below 0 it cannot go on.
    def outcomes(state: i64, action: i64, targets: mutable view[i64], chances: mutable view[f64]) -> i64
    # Writes what a state is worth under a goal, and answers whether it could.
    def worth(goal: i64, state: i64, said: mutable view[f64]) -> bool

struct AskedRows:
    # The caller's number of the first move, and how many moves each state has.
    first: i64
    moves: i64
    # The row of each state's moves, state by state, or -1 where it was not asked for.
    places: mutable darray[i64]
    ends: mutable darray[i64]
    targets: mutable darray[i64]
    chances: mutable darray[f64]
    # Room for the caller's answer.
    answered: mutable darray[i64]
    likely: mutable darray[f64]

module AskedWorlds:
    private:
        const FirstRoom: usize = 64
        const MostOutcomes: i64 = 1099511627776

        # Asks for one row, in the room that there is, and answers how many states it has.
        def answer(rows: mutable AskedRows&, state: i64, action: i64) -> i64 error[ActingError] can[ActingCaller, Abort.Panic]:
            count: i64 = ActingCaller.outcomes(state, rows.first + action, rows.answered[:], rows.likely[:])
            raise ActingError.Stopped if count < 0
            raise ActingError.Malformed if count > MostOutcomes
            count

        def widened(rows: mutable AskedRows&, count: usize) -> void can[Memory.Allocate]:
            rows.answered.resize(count)
            rows.likely.resize(count)

        def asked(rows: mutable AskedRows&, state: i64, action: i64) -> i64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            _ = |rows|
                first: i64 = try answer(rows, state, action)
                return first if first.usize() <= rows.answered.count
                widened(rows, 2 * first.usize())
            count: i64 = try answer(rows, state, action)
            raise ActingError.Malformed if count.usize() > rows.answered.count
            count

        def keep(rows: mutable AskedRows&, cell: i64, count: i64) -> void error[ActingError] can[Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if any target in rows.answered[0:count] where target < 0 or target > States
            rows.targets.extend(rows.answered[0:count])
            rows.chances.extend(rows.likely[0:count])
            rows.places[cell] <- rows.ends.count.i64()
            rows.ends.push(rows.targets.count.i64())

    public:
        # The most states, and the most steps to go.
        const States: i64 = 2147483647

        def empty(first: i64, moves: i64) -> AskedRows error[ActingError] can[Memory.Allocate]:
            raise ActingError.Malformed if first < 0 or first > States or moves < 0 or moves > States
            AskedRows{first: first, moves: moves, places: [], ends: [], targets: [], chances: [], answered: [0 for _ in 0..<FirstRoom], likely: [0.0 for _ in 0..<FirstRoom]}

        # The number of the row of a move from a state, which is asked for if it was not before.
        def row(rows: mutable AskedRows&, state: i64, action: i64) -> i64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if state < 0 or state > States or action < 0 or action >= rows.moves
            cell: i64 = state * rows.moves + action
            while rows.places.count.i64() <= state * rows.moves + rows.moves - 1 |rows|:
                rows.places.push(-1)
            if rows.places[cell] < 0:
                count: i64 = try asked(rows, state, action)
                try keep(rows, cell, count)
            rows.places[cell]

        def start(rows: AskedRows&, row: i64) -> i64 can[Abort.Panic]:
            requires row >= 0
            rows.ends[row - 1] if row > 0 else 0

        # The states that the moves reach with a positive chance after exactly so many steps, in the order met.
        def reached(rows: mutable AskedRows&, start: i64, steps: i64) -> darray[i64] error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if start < 0 or start > States or steps < 0 or steps > States
            here: mutable darray[i64] = [start]
            for depth in 0..<steps |rows, here, marks: darray[i64] = []|:
                here <- try beyond(rows, here[:], depth, &marks)
            here

    private:
        # The states one step beyond given ones, each once. A mark is the depth at which its state was last met.
        def beyond(rows: mutable AskedRows&, here: view[i64], depth: i64, marks: mutable darray[i64]&) -> darray[i64] error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            for state in here |rows, marks, next: darray[i64] = []| -> next:
                for action in 0..<rows.moves |rows, marks, next|:
                    number: i64 = try row(rows, state, action)
                    for edge in start(rows, number)..<rows.ends[number] |marks, next|:
                        target: i64 = rows.targets[edge]
                        continue if not (rows.chances[edge] > 0.0)
                        while marks.count.i64() <= target |marks|:
                            marks.push(-1)
                        continue if marks[target] == depth
                        marks[target] <- depth
                        next.push(target)
