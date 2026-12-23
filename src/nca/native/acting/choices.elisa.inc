"""
The parts of what an entity can make of its choices (THEORY §90.1). It may come to want each of several goals, which
value the state it ends in. Its moves lead elsewhere in each of three worlds: alone, among others who act, and as it
believes. The caller's number of a move is the world's, 0, 1 or 2, times one more than there are moves, plus the
move's, the last of which is what the entity does at every step if it does not choose.
"""
include "./prospects.elisa.inc"

struct ChoiceQuestion:
    start: i64
    steps: i64
    moves: i64
    # The move of an entity that does not choose, which may be the number of moves itself.
    default_action: i64

struct ChoiceWorlds:
    alone: mutable Prospects
    among: mutable AskedRows
    held: mutable Prospects

# What following fixed moves is worth from each state with some steps to go.
struct FollowedWorths:
    places: mutable NumberMap
    states: mutable darray[i64]
    steps: mutable darray[i64]
    taken: mutable darray[i64]
    worths: mutable darray[f64]
    terms: mutable darray[f64]

module Choices:
    private:
        extern log(value: f64) -> f64

        def place_of(followed: mutable FollowedWorths&, state: i64, left: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires state >= 0 and left >= 0
            place: i64 = followed.states.count.i64()
            _ = |followed|
                key: i64 = state * (AskedWorlds::States + 1) + left
                _ =
                    held: i64 = NumberMaps::found(&followed.places, key, -1)
                    return held if held >= 0
                NumberMaps::put(&followed.places, key, place)
            followed.states.push(state)
            followed.steps.push(left)
            followed.taken.push(-1)
            followed.worths.push(0.0)
            place

        # Takes the move of a state met on the way, which leads to further states with a step less to go.
        def step(followed: mutable FollowedWorths&, world: mutable AskedRows&, held: mutable Prospects&, goal: i64, default_action: i64, place: usize) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            left: i64 = followed.steps[place]
            return if left == 0
            followed.taken[place] <- |world, held|
                state: i64 = followed.states[place]
                action: i64 = default_action if default_action >= 0 else try Prospecting::chosen(held, goal, state, left)
                try AskedWorlds::row(world, state, action)
            for edge in AskedWorlds::start(world, followed.taken[place])..<world.ends[followed.taken[place]] |followed|:
                _ = place_of(followed, world.targets[edge], left - 1)

        def travel(followed: mutable FollowedWorths&, world: mutable AskedRows&, held: mutable Prospects&, goal: i64, default_action: i64) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            while place < followed.states.count |followed, world, held, place: usize = 0|:
                try step(followed, world, held, goal, default_action, place)
                place <- place + 1

        # What the first place is worth. A place comes before every place that its worth rests on.
        def added_up(followed: mutable FollowedWorths&, world: mutable AskedRows&, held: mutable Prospects&, goal: i64, default_action: i64) -> f64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            try travel(followed, world, held, goal, default_action)
            for back in 1..=followed.states.count |followed, held|:
                place: usize = followed.states.count - back
                row: i64 = followed.taken[place]
                if row < 0:
                    followed.worths[place] <- try Prospecting::value(held, goal, followed.states[place])
                else:
                    followed.terms.resize(0)
                    for edge in AskedWorlds::start(world, row)..<world.ends[row] |followed|:
                        further: i64 = place_of(followed, world.targets[edge], followed.steps[place] - 1)
                        followed.terms.push(world.chances[edge] * followed.worths[further])
                    followed.worths[place] <- ExactSum::of(followed.terms[:])
            followed.worths[0]

        # What following the moves believed best, or one fixed move, is worth in a world.
        def followed_worth(world: mutable AskedRows&, held: mutable Prospects&, goal: i64, question: ChoiceQuestion, default_action: i64) -> f64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            followed: mutable FollowedWorths = FollowedWorths{places: NumberMaps::empty(), states: [], steps: [], taken: [], worths: [], terms: []}
            _ = place_of(&followed, question.start, question.steps)
            try added_up(&followed, world, held, goal, default_action)

        def best_of(held: mutable Prospects&, goal: i64, states: view[i64]) -> f64 error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            for number, state in states.enumerate() |held, best: f64 = 0.0| -> best:
                worth: f64 = try Prospecting::value(held, goal, state)
                best <- worth if number == 0 or worth > best else best

        # Adds a goal's share of the five means.
        def add_goal(worlds: mutable ChoiceWorlds&, question: ChoiceQuestion, goal: i64, outcomes: view[i64], share: f64, parts: mutable view[f64]) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            means: f64[5] = [
                try best_of(&worlds.held, goal, outcomes),
                try Prospecting::worth(&worlds.alone, goal, question.start, question.steps),
                try followed_worth(&worlds.alone.rows, &worlds.held, goal, question, -1),
                try followed_worth(&worlds.among, &worlds.held, goal, question, -1),
                try followed_worth(&worlds.among, &worlds.held, goal, question, question.default_action)]
            for place, mean in means.enumerate() |parts|:
                parts[place + 1] <- parts[place + 1] + share * mean

        def valid(question: ChoiceQuestion, weights: view[f64]) -> bool can[Abort.Panic]:
            question.steps >= 1 and question.moves >= 1 and question.moves < AskedWorlds::States / 3 and question.default_action >= 0 and question.default_action <= question.moves and weights.len > 0 and not any weight in weights where not (weight >= 0.0)

    public:
        # Writes the log of how many states can be reached, and then the means over the goals of the best of them, of
        # what the entity can secure with its own moves, of what it secures acting on its belief, of what is left of
        # that among others, and of what it gets without choosing.
        def measure(question: ChoiceQuestion, weights: view[f64], parts: mutable view[f64]) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if parts.len != 6 or not valid(question, weights)
            total: f64 = ExactSum::of(weights)
            raise ActingError.Malformed if not (total > 0.0)
            worlds: mutable ChoiceWorlds =
                alone: Prospects = try Prospecting::opened(weights.len.i64(), 0, question.moves, false)
                among: AskedRows = try AskedWorlds::empty(question.moves + 1, question.moves + 1)
                held: Prospects = try Prospecting::opened(weights.len.i64(), 2 * (question.moves + 1), question.moves, false)
                ChoiceWorlds{alone: alone, among: among, held: held}
            for place in 0..<parts.len |parts|:
                parts[place] <- 0.0
            _ = |worlds, parts|
                outcomes: darray[i64] = try AskedWorlds::reached(&worlds.alone.rows, question.start, question.steps)
                raise ActingError.Malformed if outcomes.count == 0
                parts[0] <- log(outcomes.count.f64())
                for goal, weight in weights.enumerate() |worlds, parts|:
                    try add_goal(&worlds, question, goal.i64(), outcomes[:], weight / total, parts)
