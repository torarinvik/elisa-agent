"""
The most that a value can be expected to reach with some steps left (THEORY §90.1). The value is that of the last state
or, `along`, the sum over every state reached, so that sooner is better. What is worked out is kept.
"""
include "./asked.elisa.inc"
include "estimation/exact_sum.elisa"

# A cell belongs to a goal at a place, and a place to a state with a number of steps to go.
struct Prospects:
    rows: mutable AskedRows
    goals: i64
    along: bool
    # What each state is worth under each goal, state by state, and whether the caller has said.
    values: mutable darray[f64]
    valued: mutable darray[bool]
    places: mutable NumberMap
    worths: mutable darray[f64]
    # The best move of each cell, the first of those that tie, or -1 where it was not worked out.
    best: mutable darray[i64]
    work: mutable ProspectWork

# What one question leaves behind only as room for the next.
struct ProspectWork:
    states: mutable darray[i64]
    steps: mutable darray[i64]
    # The question that last put a place on the list.
    marks: mutable darray[i64]
    question: mutable i64
    terms: mutable darray[f64]

# Prospects that are kept between calls.
struct KeptProspects:
    memory: owned region
    ahead: mutable Prospects @memory

module Prospecting:
    private:
        # The place of a state with so many steps to go, made if there is none.
        def place_of(prospects: mutable Prospects&, state: i64, left: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires state >= 0 and left >= 0
            place: i64 = prospects.work.marks.count.i64()
            _ = |prospects|
                key: i64 = state * (AskedWorlds::States + 1) + left
                _ =
                    held: i64 = NumberMaps::found(&prospects.places, key, -1)
                    return held if held >= 0
                NumberMaps::put(&prospects.places, key, place)
            prospects.work.marks.push(-1)
            prospects.worths.extend([0.0 for _ in 0..<prospects.goals])
            prospects.best.extend([-1 for _ in 0..<prospects.goals])
            place

        # Lists a state with so many steps to go, unless this question did or its worth is known.
        def list(prospects: mutable Prospects&, goal: i64, state: i64, left: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires state >= 0 and left >= 0
            _ = |prospects|
                place: i64 = place_of(prospects, state, left)
                return if prospects.best[place * prospects.goals + goal] >= 0 or prospects.work.marks[place] == prospects.work.question
                prospects.work.marks[place] <- prospects.work.question
            prospects.work.states.push(state)
            prospects.work.steps.push(left)

        # Lists what the worth of a listed state rests on.
        def follow(prospects: mutable Prospects&, goal: i64, state: i64, left: i64) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            for action in 0..<prospects.rows.moves |prospects|:
                row: i64 = try AskedWorlds::row(&prospects.rows, state, action)
                continue if left == 1
                for edge in AskedWorlds::start(&prospects.rows, row)..<prospects.rows.ends[row] |prospects|:
                    list(prospects, goal, prospects.rows.targets[edge], left - 1)

        def ahead(prospects: mutable Prospects&, goal: i64, state: i64, left: i64) -> f64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            now: f64 = try value(prospects, goal, state) if prospects.along or left == 0 else 0.0
            return now if left == 0
            now + prospects.worths[place_of(prospects, state, left) * prospects.goals + goal]

        # What a move is worth once the worths with a step less are known.
        def summed(prospects: mutable Prospects&, goal: i64, state: i64, action: i64, left: i64) -> f64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            _ = |prospects|
                row: i64 = try AskedWorlds::row(&prospects.rows, state, action)
                prospects.work.terms.resize(0)
                for edge in AskedWorlds::start(&prospects.rows, row)..<prospects.rows.ends[row] |prospects|:
                    further: f64 = try ahead(prospects, goal, prospects.rows.targets[edge], left - 1)
                    prospects.work.terms.push(prospects.rows.chances[edge] * further)
            ExactSum::of(prospects.work.terms[:])

        def settle(prospects: mutable Prospects&, goal: i64, state: i64, left: i64) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            worth, chosen =
                for action in 0..<prospects.rows.moves |prospects, worth: f64 = 0.0, chosen: i64 = 0| -> (worth, chosen):
                    found: f64 = try summed(prospects, goal, state, action, left)
                    if action == 0 or found > worth:
                        worth <- found
                        chosen <- action
            cell: i64 = place_of(prospects, state, left) * prospects.goals + goal
            prospects.worths[cell] <- worth
            prospects.best[cell] <- chosen

        # Works out a state's worth with some steps to go, and everything that this rests on.
        def prepare(prospects: mutable Prospects&, goal: i64, state: i64, left: i64) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            prospects.work.question <- prospects.work.question + 1
            prospects.work.states.resize(0)
            prospects.work.steps.resize(0)
            list(prospects, goal, state, left)
            while listed < prospects.work.states.count |prospects, listed: usize = 0|:
                try follow(prospects, goal, prospects.work.states[listed], prospects.work.steps[listed])
                listed <- listed + 1
            # The list has a place before everything that its worth rests on.
            for back in 1..=prospects.work.states.count |prospects|:
                place: usize = prospects.work.states.count - back
                try settle(prospects, goal, prospects.work.states[place], prospects.work.steps[place])

        def valid(prospects: Prospects&, goal: i64, state: i64, left: i64, least: i64) -> bool:
            goal >= 0 and goal < prospects.goals and state >= 0 and state <= AskedWorlds::States and left >= least and left <= AskedWorlds::States

    public:
        def opened(goals: i64, first: i64, moves: i64, along: bool) -> Prospects error[ActingError] can[Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if goals < 1 or goals > AskedWorlds::States or moves < 1
            rows: AskedRows = try AskedWorlds::empty(first, moves)
            Prospects{rows: rows, goals: goals, along: along, values: [], valued: [], places: NumberMaps::empty(), worths: [], best: [], work: ProspectWork{states: [], steps: [], marks: [], question: 0, terms: []}}

        def kept(goals: i64, moves: i64, along: bool) -> KeptProspects error[ActingError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            ahead: Prospects = try opened(goals, 0, moves, along)
            KeptProspects{memory: move memory, ahead: ahead}

        # What the caller says a state is worth under a goal.
        def value(prospects: mutable Prospects&, goal: i64, state: i64) -> f64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            requires goal >= 0 and state >= 0
            while prospects.values.count.i64() < (state + 1) * prospects.goals |prospects|:
                prospects.values.push(0.0)
                prospects.valued.push(false)
            cell: i64 = state * prospects.goals + goal
            if not prospects.valued[cell]:
                raise ActingError.Stopped if not ActingCaller.worth(goal, state, prospects.values[cell:cell + 1])
                prospects.valued[cell] <- true
            prospects.values[cell]

        # What acting best from a state with some steps to go is worth.
        def worth(prospects: mutable Prospects&, goal: i64, state: i64, left: i64) -> f64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if not valid(prospects, goal, state, left, 0)
            return 0.0 if left == 0 and prospects.along
            return try value(prospects, goal, state) if left == 0
            try prepare(prospects, goal, state, left)
            prospects.worths[place_of(prospects, state, left) * prospects.goals + goal]

        # The best move from a state with some steps to go, at least one.
        def chosen(prospects: mutable Prospects&, goal: i64, state: i64, left: i64) -> i64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if not valid(prospects, goal, state, left, 1)
            try prepare(prospects, goal, state, left)
            prospects.best[place_of(prospects, state, left) * prospects.goals + goal]

        # What each move from a state is worth, if acting best after it.
        def moves(prospects: mutable Prospects&, goal: i64, state: i64, left: i64, worths: mutable view[f64]) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if not valid(prospects, goal, state, left, 1) or worths.len.i64() != prospects.rows.moves
            try prepare(prospects, goal, state, left)
            for action in 0..<prospects.rows.moves |prospects, worths|:
                worths[action] <- try summed(prospects, goal, state, action, left)
