"""
How far to look ahead in each context, learned over calls (THEORY §89.5). Contexts are numbers from 0 on. A context's row
has the loss learned for each depth, or -1.
"""

struct DepthRule:
    # What the newest loss counts for in the running mean.
    rate: f64
    # The deepest is looked to for the first `settle` choices in a context and every `check`-th after.
    settle: i64
    check: i64

struct LearnedDepths:
    memory: owned region
    depths: darray[i64] @memory
    costs: darray[f64] @memory
    rule: DepthRule
    visits: mutable darray[i64] @memory
    losses: mutable darray[f64] @memory

module LearningDepths:
    private:
        # Makes room for a context that was not met before.
        def met(learned: mutable LearnedDepths&, context: i64) -> void error[HorizonError] can[Memory.Allocate]:
            raise HorizonError.InvalidEpisode if context < 0 or context > learned.visits.count.i64()
            if context == learned.visits.count.i64():
                learned.visits.push(0)
                for _ in learned.depths |learned|:
                    learned.losses.push(-1.0)

        def model(depths: view[i64], costs: view[f64], rule: DepthRule) -> void error[HorizonError] can[Memory.Allocate, Abort.Panic]:
            visits: i64[1] = [0]
            losses: darray[f64] = [-1.0 for _ in depths]
            try AdaptiveHorizon::validate_model(depths, costs, rule.rate, rule.settle, rule.check, visits[:], losses[:])

    public:
        # Depths come in ascending order, each with what looking to it costs.
        def opened(depths: view[i64], costs: view[f64], rate: f64, settle: i64, check: i64) -> LearnedDepths error[HorizonError] can[Memory.Allocate, Abort.Panic]:
            rule: DepthRule = DepthRule{rate: rate, settle: settle, check: check}
            try model(depths, costs, rule)
            region memory(4096)
            LearnedDepths{memory: move memory, depths: [depth for depth in depths], costs: [cost for cost in costs], rule: rule, visits: [], losses: []}

        # Takes over what was learned of a context before.
        def resumed(learned: mutable LearnedDepths&, context: i64, visits: i64, losses: view[f64]) -> void error[HorizonError] can[Memory.Allocate, Abort.Panic]:
            raise HorizonError.InvalidModel if losses.len != learned.depths.count or visits < 0 or (any loss in losses where not ((loss >= 0.0 and loss - loss == 0.0) or loss == -1.0))
            try met(learned, context)
            learned.visits[context] <- visits
            for column, loss in losses.enumerate() |learned|:
                learned.losses[context.usize() * losses.len + column] <- loss

        # The depth to look to now in a context, which counts as a choice made there.
        def chosen(learned: mutable LearnedDepths&, context: i64) -> i64 error[HorizonError] can[Memory.Allocate, Abort.Panic]:
            try met(learned, context)
            visits: i64 = learned.visits[context]
            raise HorizonError.CounterExhausted if visits == 9223372036854775807
            learned.visits[context] <- visits + 1
            width: i64 = learned.depths.count.i64()
            AdaptiveHorizon::choose(learned.depths[:], learned.costs[:], learned.losses[context * width:(context + 1) * width], visits, learned.rule.settle, learned.rule.check)

        # Takes in the best deep value and the deep value of the choice at each depth, negative infinity for none.
        def judged(learned: mutable LearnedDepths&, context: i64, best: f64, values: view[f64]) -> void error[HorizonError] can[Memory.Allocate, Abort.Panic]:
            raise HorizonError.InvalidEpisode if values.len != learned.depths.count
            try AdaptiveHorizon::validate_values(best, values)
            try met(learned, context)
            try AdaptiveHorizon::judge(context, best, values, learned.rule.rate, learned.losses[:])

        # Writes the losses learned in a context, and answers how many choices were made there.
        def state(learned: LearnedDepths&, context: i64, losses: mutable view[f64]) -> i64 error[HorizonError] can[Abort.Panic]:
            raise HorizonError.InvalidEpisode if context < 0 or context >= learned.visits.count.i64() or losses.len != learned.depths.count
            for column in 0..<losses.len |losses| -> learned.visits[context]:
                losses[column] <- learned.losses[context.usize() * losses.len + column]
