"""
Thinking (THEORY §76): concepts asked in turn for hypotheses and risks, until one is put out, the step is settled or the
budget would be passed. What a concept, a hypothesis or an asking of the kernel is stays with the caller.
"""
error ThinkingError:
    # A count is out of range, or the budget is not a number from 0 on.
    Rule
    # The caller could not go on.
    Stopped
    # A concept costs less than nothing or no number.
    Cost
    # A chance or a risk does not lie between 0 and 1.
    Risk
    # An opinion has no chance, or not one for each hypothesis.
    Chances
    # What an asking cost is not a finite number from 0 on.
    AskingCost

struct ThinkingRule:
    # The risk of going on where no concept reads it.
    wait: f64
    budget: f64
    # The most askings served in a step, and the most traversals of the concepts.
    rounds: i64
    passes: i64

# How a step stands. The best hypothesis is a place among the last chances, or -1.
struct ThinkingState:
    best: mutable i64
    chance: mutable f64
    wait: mutable f64
    act: mutable f64
    asked: mutable i64
    cost: mutable f64
    asks: mutable i64
    # Whether the best hypothesis is taken, and whether a concept read the risk of putting out now.
    taken: mutable bool
    given: mutable bool

# The least chance, and a bound on the risk of going on as a multiple of that of putting out now.
struct ThinkingBounds:
    chance: f64
    ratio: f64
    # The ratio must be at most the bound, and not at least.
    greatest: bool

effect ThinkingCaller:
    # Goes to the concept of a place in the order of the host and writes its cost. Answers 1, or 0 where there is none,
    # and a number below 0 to end.
    def concept(place: i64, cost: mutable view[f64]) -> i64
    # Asks the concept. Writes the risks of going on and of putting out now, not a number for one it does not read.
    # Answers how many chances it gives, None for none, Uneven where the hypotheses are not as many, and else ends.
    def opinion(risks: mutable view[f64]) -> i64
    def chances(output: mutable view[f64]) -> bool
    # Whether the concept said that the step is settled: 1 or 0, and a number below 0 to end.
    def settled() -> i64
    # Writes the least chance, the bound of the ratio, and 1 if it is the greatest and not the least.
    def bounds(state: ThinkingState&, output: mutable view[f64]) -> bool
    # Whether the hypothesis is an asking that can be served: 1 or 0, and a number below 0 to end.
    def asking(hypothesis: i64) -> i64
    # Serves it with what is left of the budget, notes the answer and writes what it cost.
    def served(hypothesis: i64, left: f64, cost: mutable view[f64]) -> bool

module Deciding:
    public:
        const None: i64 = -1
        const Uneven: i64 = -2

        # Whether a chance and the two risks meet the bounds.
        def meets(chance: f64, wait: f64, act: f64, bounds: ThinkingBounds) -> bool:
            return false if chance < bounds.chance
            return act > 0.0 and wait <= bounds.ratio * act if bounds.greatest
            wait >= bounds.ratio * act

        def between(value: f64) -> bool:
            value >= 0.0 and value <= 1.0

    private:
        def is_number(value: f64) -> bool:
            value >= 0.0 or value < 0.0

        def yes(answer: i64) -> bool error[ThinkingError]:
            raise ThinkingError.Stopped if answer < 0
            answer > 0

        def fresh(state: mutable ThinkingState&) -> void:
            state.best <- -1
            state.chance <- 0.0
            state.act <- 1.0
            state.taken <- false
            state.given <- false

        def take_chances(state: mutable ThinkingState&, count: i64) -> void error[ThinkingError] can[ThinkingCaller, Memory.Allocate, Abort.Panic]:
            raise ThinkingError.Chances if count == 0 or count == Uneven
            chances: mutable darray[f64] = [0.0 for _ in 0..<count]
            raise ThinkingError.Stopped if not ThinkingCaller.chances(chances[:])
            state.chance <- -1.0
            for place, chance in chances.enumerate() |state|:
                raise ThinkingError.Risk if not between(chance)
                continue if chance <= state.chance
                state.best <- place.i64()
                state.chance <- chance

        # Takes in the risks that a concept reads, and gives how many chances it has.
        def take_risks(state: mutable ThinkingState&, count: i64, wait: f64, act: f64) -> i64 error[ThinkingError]:
            raise ThinkingError.Stopped if count < Uneven
            raise ThinkingError.Risk if (is_number(wait) and not between(wait)) or (is_number(act) and not between(act))
            state.wait <- wait if is_number(wait) else state.wait
            state.act <- act if is_number(act) else state.act
            state.given <- state.given or is_number(act)
            count

        # Asks the concept gone to for the risks, and answers how many chances it gives.
        def told_risks(state: mutable ThinkingState&) -> i64 error[ThinkingError] can[ThinkingCaller, Abort.Panic]:
            risks: mutable f64[2] = [0.0, 0.0]
            count: i64 = ThinkingCaller.opinion(risks[:])
            try take_risks(state, count, risks[0], risks[1])

        # Asks the concept gone to, and sums up the step.
        def take_opinion(state: mutable ThinkingState&) -> void error[ThinkingError] can[ThinkingCaller, Memory.Allocate, Abort.Panic]:
            _ = |state|
                count: i64 = try told_risks(state)
                if count != None:
                    try take_chances(state, count)
            state.act <- state.act if state.given or state.best < 0 else 1.0 - state.chance

        def told_bounds(state: ThinkingState&) -> ThinkingBounds error[ThinkingError] can[ThinkingCaller]:
            told: mutable f64[3] = [0.0, 0.0, 0.0]
            raise ThinkingError.Stopped if not ThinkingCaller.bounds(state, told[:])
            ThinkingBounds{chance: told[0], ratio: told[1], greatest: told[2] != 0.0}

        # Goes to a concept and asks it. Answers 1, 0 where there is none, and -1 where the budget does not allow it.
        def ask(state: mutable ThinkingState&, budget: f64, place: i64) -> i64 error[ThinkingError] can[ThinkingCaller, Memory.Allocate, Abort.Panic]:
            state.cost <- |state|
                cost: mutable f64[1] = [0.0]
                _ =
                    there: i64 = ThinkingCaller.concept(place, cost[:])
                    raise ThinkingError.Stopped if there < 0
                    return 0 if there == 0
                raise ThinkingError.Cost if not (cost[0] >= 0.0)
                return -1 if state.cost + cost[0] > budget
                state.cost + cost[0]
            state.asked <- state.asked + 1
            try take_opinion(state)
            1

        # Asks the concepts once each. True if there were any and all were asked, so that a further traversal may change
        # the step.
        def traverse(state: mutable ThinkingState&, budget: f64) -> bool error[ThinkingError] can[ThinkingCaller, Memory.Allocate, Abort.Panic]:
            while place >= 0 |state, place: i64 = 0| -> false:
                _ = |state|
                    there: i64 = try ask(state, budget, place)
                    return there == 0 and place > 0 if there <= 0
                if state.best >= 0:
                    state.taken <- meets(state.chance, state.wait, state.act, (try told_bounds(state)))
                return false if state.taken or (try yes(ThinkingCaller.settled()))
                place <- place + 1

        def serve(state: mutable ThinkingState&, budget: f64) -> void error[ThinkingError] can[ThinkingCaller, Abort.Panic]:
            state.cost <-
                cost: mutable f64[1] = [0.0]
                raise ThinkingError.Stopped if not ThinkingCaller.served(state.best, budget - state.cost, cost[:])
                raise ThinkingError.AskingCost if not (cost[0] >= 0.0) or cost[0] - cost[0] != 0.0
                state.cost + cost[0]
            state.asks <- state.asks + 1
            fresh(state)

        def traverse_all(state: mutable ThinkingState&, budget: f64, passes: i64) -> i64 error[ThinkingError] can[ThinkingCaller, Memory.Allocate, Abort.Panic]:
            while try traverse(state, budget) |state, left: i64 = passes| -> left:
                break if left <= 1
                left <- left - 1

    public:
        # Thinks a step through. A hypothesis taken that is an asking is served, and the concepts are asked again from the
        # first; past the rounds allowed it is not, and nothing is put out.
        def think(rule: ThinkingRule) -> ThinkingState error[ThinkingError] can[ThinkingCaller, Memory.Allocate, Abort.Panic]:
            raise ThinkingError.Rule if rule.rounds < 0 or rule.passes < 1 or not (rule.budget >= 0.0)
            raise ThinkingError.Risk if not between(rule.wait)
            state: mutable ThinkingState = ThinkingState{best: -1, chance: 0.0, wait: rule.wait, act: 1.0, asked: 0, cost: 0.0, asks: 0, taken: false, given: false}
            try think_on(&state, rule)

    private:
        def think_on(state: mutable ThinkingState&, rule: ThinkingRule) -> ThinkingState error[ThinkingError] can[ThinkingCaller, Memory.Allocate, Abort.Panic]:
            passes: mutable i64 = try traverse_all(state, rule.budget, rule.passes)
            while state.taken and (try yes(ThinkingCaller.asking(state.best))) |state, passes| -> state[0]:
                if state.asks == rule.rounds:
                    state.taken <- false
                    break
                try serve(state, rule.budget)
                passes <- try traverse_all(state, rule.budget, passes)
