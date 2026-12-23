"""
The C interface of thinking (THEORY §76): concepts are asked in turn for hypotheses and risks, until one is put out, the
step is settled or the budget would be passed. The function must not unwind:

    int64_t ask(void *context, int64_t question, int64_t number, double *values, size_t count)

    question   number      values                                 answer
    0          place       writes the cost of a concept           1, or 0 where there is none at this place
    1          place       writes the risks of going on and of    how many chances the concept gives, or -1 for none
                           putting out now, NaN where not read
    2          place       writes the chances                     0
    3          place                                              whether the concept says that the step is settled
    4                      reads the state, writes the least      0
                           chance, the bound of the ratio and
                           whether it is the greatest
    5          hypothesis                                         whether it is an asking that can be served
    6          hypothesis  reads what is left of the budget,      0
                           writes what serving it cost

A number below 0 where none is said ends the thinking, which then answers 281, and -2 after question 1 says that the
hypotheses are not as many as the chances. A state is the best hypothesis, its chance, the two risks, how many concepts
were asked, what was spent and how many askings were served. Of question 4 `count` is 7.

`think` writes the state at the end and whether the best hypothesis is put out. A hypothesis is its place among the
chances given last. An asking taken is served and the concepts are asked again from the first, at most `rounds` times,
after which nothing is put out. `passes` is how often at most the concepts are gone through while nothing is put out.
"""
include "../../public/thinking/steps.elisa"

struct ElisaAgentThinkingRule layout(c):
    # The risk of going on where no concept reads it.
    wait: f64
    budget: f64
    rounds: i64
    passes: i64

module ThinkingInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def asked(entry: void&, context: uintptr, question: i64, number: i64, values: mutable view[f64]) -> i64 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires values.len > 0
            entry.call_as[fn(uintptr, i64, i64, mutable f64&, usize) -> i64](context, question, number, &values[0], values.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def asked_only(entry: void&, context: uintptr, question: i64, number: i64) -> i64 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            nothing: mutable f64[1] = [0.0]
            asked(entry, context, question, number, nothing[:])

        # A hypothesis is its place among the chances given last. There is none where the state has -1.
        def place_of(hypothesis: Hypothesis) -> i64:
            match hypothesis:
                Hypothesis.Answer(place): place
                Hypothesis.Asking(place): place

        def row(state: ThinkingState&, output: mutable view[f64]) -> void can[Abort.Panic]:
            best: i64 = place_of(state.best if state.best != null else Hypothesis.Answer(-1))
            for place, value in [best.f64(), state.chance, state.wait, state.act, state.asked.f64(), state.cost, state.asks.f64()].enumerate() |output|:
                output[place] <- value

        def answered(answer: i64) -> i64 error[ThinkingError]:
            raise ThinkingError.Stopped if answer < 0
            answer

        # What a concept reads, or null for what is no number.
        def read(value: f64) -> f64?:
            value if value == value else null

        def supposed(entry: void&, context: uintptr, place: i64, count: i64) -> darray[Supposed] error[ThinkingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise ThinkingError.Stopped if count < -2
            return [] if count <= 0
            chances: mutable darray[f64] = [0.0 for _ in 0..<count]
            _ = |chances|
                try answered(asked(entry, context, 2, place, chances[:]))
            [Supposed{hypothesis: Hypothesis.Answer(at.i64()), chance: chance} for at, chance in chances.enumerate()]

        def opinion(entry: void&, context: uintptr, place: i64) -> Opinion error[ThinkingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            risks: mutable f64[2] = [0.0, 0.0]
            count: i64 = asked(entry, context, 1, place, risks[:])
            found: darray[Supposed] = try supposed(entry, context, place, count)
            settled: bool = (try answered(asked_only(entry, context, 3, place))) > 0
            Opinion{supposed: found, reads: count != -1, wait: read(risks[0]), act: read(risks[1]), settled: settled}

        def bounds(entry: void&, context: uintptr, state: ThinkingState&) -> ThinkingBounds error[ThinkingError] can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            values: mutable f64[7] = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
            row(state, values[:])
            _ = |values|
                try answered(asked(entry, context, 4, 0, values[:]))
            ThinkingBounds{chance: values[0], ratio: values[1], greatest: values[2] != 0.0}

        def cost(entry: void&, context: uintptr, place: i64) -> f64? error[ThinkingError] can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            cost: mutable f64[1] = [0.0]
            return null if (try answered(asked(entry, context, 0, place, cost[:]))) == 0
            cost[0]

        def served(entry: void&, context: uintptr, place: i64, left: f64) -> f64 error[ThinkingError] can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            cost: mutable f64[1] = [left]
            _ = |cost|
                try answered(asked(entry, context, 6, place, cost[:]))
            cost[0]

        handler static CalledConcepts(entry: void&, context: uintptr) for Concepts:
            def cost(place: usize) -> f64? error[ThinkingError]:
                try ThinkingInterface::cost(entry, context, place.i64())

            def opinion(place: usize) -> Opinion error[ThinkingError]:
                try ThinkingInterface::opinion(entry, context, place.i64())

            def bounds(state: ThinkingState&) -> ThinkingBounds error[ThinkingError]:
                try ThinkingInterface::bounds(entry, context, state)

            def servable(hypothesis: Hypothesis) -> bool error[ThinkingError]:
                (try answered(asked_only(entry, context, 5, place_of(hypothesis)))) > 0

            def serve(hypothesis: Hypothesis, left: f64) -> f64 error[ThinkingError]:
                try served(entry, context, place_of(hypothesis), left)

        def status(reason: ThinkingError) -> i32:
            match reason:
                ThinkingError.Rule: 280
                ThinkingError.Stopped: 281
                ThinkingError.Cost: 286
                ThinkingError.Risk: 287
                ThinkingError.Chances: 288
                ThinkingError.AskingCost: 286

        def thought(rule: ElisaAgentThinkingRule&, entry: void&, context: uintptr) -> ThinkingState error[ThinkingError] can[Memory.Allocate, Abort.Panic]:
            can Concepts with CalledConcepts(entry, context):
                return try Thinking::think(ThinkingRule{wait: rule.wait, budget: rule.budget, rounds: rule.rounds, passes: rule.passes})

    public:
        def think(rule: ElisaAgentThinkingRule&, ask: uintptr, context: uintptr, state: mutable view[f64], out: mutable view[u32]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or state.len != 7 or out.len != 1
            catch thought(rule, (ask.cast[void&] can Unsafe.PointerCast), context):
                ended:
                    row(&ended, state)
                    out[0] <- 1 if ended.taken else 0
                    Success
                error reason: status(reason)

export fn elisa_agent_think(rule: ElisaAgentThinkingRule&, ask: uintptr, context: uintptr, state: mutable view[f64], out: mutable view[u32]) -> i32 = ThinkingInterface::think
