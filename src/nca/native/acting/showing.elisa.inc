"""
What actions show, and the belief it leaves (THEORY §89.2). A belief weighs places, each a world with a state in it, by
the caller's numbers from 0 on. In a place an action leads to a place, shows an outcome and pays a reward, which the
caller tells once for each place and action.
"""
include "../planner/rows.elisa.inc"
include "estimation/exact_sum.elisa"

error ShowingError:
    # A number is out of range, a place is weighed twice, or the caller asks within its own answer.
    Malformed
    # The caller could not go on.
    Stopped
    # Weighing further places would exceed the budget.
    Exhausted

effect ShowingCaller:
    # Writes the place that an action leads to and the outcome that it shows, and what it pays; answers whether it could.
    def moved(place: i64, act: i64, leads: mutable view[i64], paid: mutable view[f64]) -> bool
    # Writes what a belief is worth at the horizon; answers whether it could.
    def horizon(places: view[i64], weights: view[f64], said: mutable view[f64]) -> bool
    # What a policy does on a belief, or a number below 0 if it could not say.
    def followed(places: view[i64], weights: view[f64]) -> i64

# Where each action leads from each place asked about.
struct ShownMoves:
    rows: mutable NumberMap
    afters: mutable darray[i64]
    outcomes: mutable darray[i64]
    paid: mutable darray[f64]
    asking: mutable bool

struct ToldMove:
    after: i64
    outcome: i64
    paid: f64

# A belief split by what an action shows. Each outcome is a group, in the order met.
struct SplitBelief:
    reward: mutable f64
    outcomes: mutable darray[i64]
    chances: mutable darray[f64]
    # Of each weighed place its row of moves, its weight and its group, and the places group by group.
    rows: mutable darray[i64]
    weights: mutable darray[f64]
    groups: mutable darray[i64]
    ends: mutable darray[i64]
    order: mutable darray[i64]
    # The group of each outcome.
    numbers: mutable NumberMap

# A belief as a list of places and their weights, with the slot of each place.
struct HeldBelief:
    places: mutable darray[i64]
    weights: mutable darray[f64]
    slots: mutable NumberMap

module ShownBeliefs:
    private:
        def valid(number: i64) -> bool:
            number >= 0 and number <= Most

        def told(moves: mutable ShownMoves&, place: i64, act: i64) -> ToldMove error[ShowingError] can[ShowingCaller]:
            leads: mutable i64[2] = [-1, -1]
            paid: mutable f64[1] = [0.0]
            _ = |moves|
                moves.asking <- true
                could: bool = ShowingCaller.moved(place, act, leads[:], paid[:])
                moves.asking <- false
                raise ShowingError.Stopped if not could
            ToldMove{after: leads[0], outcome: leads[1], paid: paid[0]}

        def ask(moves: mutable ShownMoves&, place: i64, act: i64) -> void error[ShowingError] can[ShowingCaller, Memory.Allocate, Abort.Panic]:
            move_told: ToldMove = try told(moves, place, act)
            raise ShowingError.Malformed if not valid(move_told.after) or not valid(move_told.outcome)
            moves.afters.push(move_told.after)
            moves.outcomes.push(move_told.outcome)
            moves.paid.push(move_told.paid)

        # Puts a place weighed into the group of what the action shows there.
        def sort(split: mutable SplitBelief&, moves: mutable ShownMoves&, place: i64, weight: f64, act: i64) -> void error[ShowingError] can[ShowingCaller, Memory.Allocate, Abort.Panic]:
            group: i64 = |split, moves|
                found: i64 = try row(moves, place, act)
                split.rows.push(found)
                split.reward <- split.reward + weight * moves.paid[found]
                group_of(split, moves.outcomes[found])
            split.weights.push(weight)
            split.groups.push(group)
            split.chances[group] <- split.chances[group] + weight

        # The group of an outcome, a new one if none has it.
        def group_of(split: mutable SplitBelief&, outcome: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires outcome >= 0
            _ =
                held: i64 = NumberMaps::found(&split.numbers, outcome, -1)
                return held if held >= 0
            group: i64 = split.outcomes.count.i64()
            NumberMaps::put(&split.numbers, outcome, group)
            split.outcomes.push(outcome)
            split.chances.push(0.0)
            split.ends.push(0)
            group

        # Orders the weighed places by group, those of a group as they came.
        def arrange(split: mutable SplitBelief&) -> void can[Memory.Allocate, Abort.Panic]:
            for group in split.groups |split|:
                split.ends[group] <- split.ends[group] + 1
            for group in 1..<split.ends.count |split|:
                split.ends[group] <- split.ends[group] + split.ends[group - 1]
            split.order.resize(split.rows.count)
            for back in 1..=split.groups.count |split, free: darray[i64] = split.ends.clone()|:
                entry: usize = split.groups.count - back
                free[split.groups[entry]] <- free[split.groups[entry]] - 1
                split.order[free[split.groups[entry]]] <- entry.i64()

    public:
        # The greatest number of a place, an action or an outcome.
        const Most: i64 = 2147483647

        def moves() -> ShownMoves can[Memory.Allocate]:
            ShownMoves{rows: NumberMaps::empty(), afters: [], outcomes: [], paid: [], asking: false}

        def split() -> SplitBelief can[Memory.Allocate]:
            SplitBelief{reward: 0.0, outcomes: [], chances: [], rows: [], weights: [], groups: [], ends: [], order: [], numbers: NumberMaps::empty()}

        def held() -> HeldBelief can[Memory.Allocate]:
            HeldBelief{places: [], weights: [], slots: NumberMaps::empty()}

        # The row of where an action leads from a place, which the caller tells if it did not before.
        def row(moves: mutable ShownMoves&, place: i64, act: i64) -> i64 error[ShowingError] can[ShowingCaller, Memory.Allocate, Abort.Panic]:
            raise ShowingError.Malformed if moves.asking or not valid(place) or not valid(act)
            key: i64 = place * (Most + 1) + act
            if not NumberMaps::holds(&moves.rows, key):
                try ask(moves, place, act)
                NumberMaps::put(&moves.rows, key, moves.afters.count.i64() - 1)
            NumberMaps::found(&moves.rows, key, -1)

        # Forgets the belief held and keeps the room.
        def clear(belief: mutable HeldBelief&) -> void can[Abort.Panic]:
            belief.places.resize(0)
            belief.weights.resize(0)
            NumberMaps::clear(&belief.slots)

        # Adds a weight to a place, which is listed when it is new.
        def add(belief: mutable HeldBelief&, place: i64, weight: f64) -> void can[Memory.Allocate, Abort.Panic]:
            requires place >= 0
            slot: i64 = NumberMaps::found(&belief.slots, place, -1)
            if slot >= 0:
                belief.weights[slot] <- belief.weights[slot] + weight
            else:
                NumberMaps::put(&belief.slots, place, belief.places.count.i64())
                belief.places.push(place)
                belief.weights.push(weight)

        def take(belief: mutable HeldBelief&, places: view[i64], weights: view[f64]) -> void error[ShowingError] can[Memory.Allocate, Abort.Panic]:
            raise ShowingError.Malformed if places.len != weights.len or any place in places where not valid(place)
            clear(belief)
            for place, number in places.enumerate() |belief|:
                add(belief, number, weights[place])
            raise ShowingError.Malformed if belief.places.count != places.len

        # Splits the places of positive weight by what an action shows there.
        def split_by(split: mutable SplitBelief&, moves: mutable ShownMoves&, places: view[i64], weights: view[f64], act: i64) -> void error[ShowingError] can[ShowingCaller, Memory.Allocate, Abort.Panic]:
            requires places.len == weights.len
            empty(split)
            for place, number in places.enumerate() |split, moves|:
                continue if not (weights[place] > 0.0)
                try sort(split, moves, number, weights[place], act)
            arrange(split)

        # Holds the belief that a group leaves, of weight one in all.
        def gather(belief: mutable HeldBelief&, split: SplitBelief&, moves: ShownMoves&, group: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires group >= 0 and group < split.ends.count.i64()
            clear(belief)
            for entry in split.order[(split.ends[group - 1] if group > 0 else 0):split.ends[group]] |belief|:
                add(belief, moves.afters[split.rows[entry]], split.weights[entry])
            for slot in 0..<belief.weights.count |belief|:
                belief.weights[slot] <- belief.weights[slot] / split.chances[group]

        # Holds what is left of a belief once an action showed an outcome: nothing if it could not.
        def narrow(belief: mutable HeldBelief&, split: mutable SplitBelief&, moves: mutable ShownMoves&, places: view[i64], weights: view[f64], act: i64, outcome: i64) -> void error[ShowingError] can[ShowingCaller, Memory.Allocate, Abort.Panic]:
            requires places.len == weights.len
            try split_by(split, moves, places, weights, act)
            clear(belief)
            for entry in 0..<split.rows.count |belief|:
                continue if moves.outcomes[split.rows[entry]] != outcome
                add(belief, moves.afters[split.rows[entry]], split.weights[entry])
            total: f64 = ExactSum::of(belief.weights[:])
            for slot in 0..<belief.weights.count |belief|:
                belief.weights[slot] <- belief.weights[slot] / total

    private:
        def empty(split: mutable SplitBelief&) -> void can[Abort.Panic]:
            split.reward <- 0.0
            split.outcomes.resize(0)
            split.chances.resize(0)
            split.rows.resize(0)
            split.weights.resize(0)
            split.groups.resize(0)
            split.ends.resize(0)
            NumberMaps::clear(&split.numbers)
