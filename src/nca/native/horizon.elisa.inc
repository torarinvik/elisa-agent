extern log(x: f64) -> f64

error HorizonError:
    InvalidModel
    InvalidEpisode
    CounterExhausted

# Persistent depth selection in a declared context vocabulary (§89.5).
# Counters and losses are caller-owned. -1 marks a loss not yet learned.
module AdaptiveHorizon:
    private:
        def finite(value: f64) -> bool:
            value - value == 0.0

        def unvalued(value: f64) -> bool:
            value < 0.0 and not finite(value)

        def revised(prior: f64, regret: f64, rate: f64) -> f64:
            if prior < 0.0:
                regret
            else:
                # Keep the convex update inside its endpoints at the
                # finite floating-point limits.
                estimate: f64 = prior + rate * (regret - prior)
                if regret >= prior:
                    regret if estimate > regret else (prior if estimate < prior else estimate)
                else:
                    prior if estimate > prior else (regret if estimate < regret else estimate)

        def validate_audits(width: i64, length: i64, audit_steps: view[i64], best: view[f64], values: view[f64]) -> void error[HorizonError] can[Abort.Panic]:
            raise HorizonError.InvalidEpisode if audit_steps.len != best.len or values.len.i64() % width != 0 or values.len.i64() / width != best.len.i64()
            for audit, step in audit_steps.enumerate() |previous: mutable i64 = -1|:
                raise HorizonError.InvalidEpisode if step <= previous or step >= length
                try validate_values(best[audit], values[audit * width:(audit + 1) * width])
                previous <- step

    public:
        def validate_contexts(contexts: view[i64], visits: view[i64]) -> void error[HorizonError] can[Memory.Allocate, Abort.Panic]:
            for context in contexts |pending: mutable darray[i64] = [0 for _ in visits]|:
                raise HorizonError.InvalidEpisode if context < 0 or context >= visits.len.i64()
                raise HorizonError.CounterExhausted if pending[context] >= 9223372036854775807 - visits[context]
                pending[context] += 1

        def validate_values(best: f64, values: view[f64]) -> void error[HorizonError] can[Abort.Panic]:
            raise HorizonError.InvalidEpisode if not finite(best)
            for value in values:
                if not unvalued(value):
                    raise HorizonError.InvalidEpisode if not (finite(value) and value <= best and finite(best - value))

        def update(best: f64, values: view[f64], rate: f64, losses: mutable view[f64]) -> void can[Abort.Panic]:
            requires values.len == losses.len
            for index, value in values.enumerate() |losses|:
                if not unvalued(value):
                    losses[index] <- revised(losses[index], best - value, rate)

        def choose(depths: view[i64], costs: view[f64], losses: view[f64], visits: i64, settle: i64, check: i64) -> i64 can[Abort.Panic]:
            if visits < settle or visits % check == 0:
                depths[depths.len - 1]
            else:
                best, _ =
                    for index, loss in losses.enumerate() |best: mutable i64 = 0, price: mutable f64 = -log(0.0)| -> (best, price):
                        if loss >= 0.0:
                            total: f64 = loss + costs[index]
                            if total < price:
                                best <- index
                                price <- total
                depths[best]

        def validate_model(depths: view[i64], costs: view[f64], rate: f64, settle: i64, check: i64, visits: view[i64], losses: view[f64]) -> void error[HorizonError] can[Abort.Panic]:
            width: i64 = depths.len.i64()
            raise HorizonError.InvalidModel if width < 1 or costs.len != depths.len or visits.len == 0 or losses.len.i64() % width != 0 or losses.len.i64() / width != visits.len.i64()
            raise HorizonError.InvalidModel if settle < 1 or check < 1 or not (rate > 0.0 and rate <= 1.0)
            raise HorizonError.InvalidModel if (any price in costs where not finite(price)) or (any count in visits where count < 0)
            raise HorizonError.InvalidModel if any loss in losses where not ((loss >= 0.0 and finite(loss)) or loss == -1.0)
            for index in 1..<width:
                raise HorizonError.InvalidModel if depths[index] <= depths[index - 1]

        # An audit is attached to an episode index and applied after its
        # depth is selected. An unvalued depth uses negative infinity.
        # All validation precedes changes to counts, losses, and output.
        def run(depths: view[i64], costs: view[f64], rate: f64, settle: i64, check: i64, contexts: view[i64], audit_steps: view[i64], best: view[f64], values: view[f64], visits: mutable view[i64], losses: mutable view[f64], selected: mutable view[i64]) -> void error[HorizonError] can[Memory.Allocate, Abort.Panic]:
            try validate_model(depths, costs, rate, settle, check, visits, losses)
            width: i64 = depths.len.i64()
            raise HorizonError.InvalidEpisode if selected.len != contexts.len
            try validate_contexts(contexts, visits)
            try validate_audits(width, contexts.len.i64(), audit_steps, best, values)
            for step, context in contexts.enumerate() |visits, losses, selected, audit: mutable i64 = 0|:
                base: i64 = context * width
                selected[step] <- choose(depths, costs, losses[base:base + width], visits[context], settle, check)
                visits[context] += 1
                if audit < audit_steps.len.i64() and audit_steps[audit] == step:
                    _ = |losses|
                        measured = values[audit * width:(audit + 1) * width]
                        row: mutable view[f64] = losses[base:base + width]
                        raise HorizonError.InvalidEpisode if measured.len != row.len
                        update(best[audit], measured, rate, row)
                    audit += 1

        def judge(context: i64, best: f64, values: view[f64], rate: f64, losses: mutable view[f64]) -> void error[HorizonError] can[Abort.Panic]:
            row: mutable view[f64] = |losses|
                width = values.len.i64()
                raise HorizonError.InvalidModel if width < 1 or losses.len.i64() % width != 0 or context < 0 or context >= losses.len.i64() / width
                raise HorizonError.InvalidModel if not (rate > 0.0 and rate <= 1.0)
                base = context * width
                losses[base:base + width]
            raise HorizonError.InvalidModel if values.len != row.len
            for loss in row:
                raise HorizonError.InvalidModel if not ((loss >= 0.0 and finite(loss)) or loss == -1.0)
            try validate_values(best, values)
            update(best, values, rate, row)
