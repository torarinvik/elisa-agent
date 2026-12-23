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
include "../../acting/deciding.elisa.inc"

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

        def row(state: ThinkingState&, output: mutable view[f64]) -> void can[Abort.Panic]:
            for place, value in [state.best.f64(), state.chance, state.wait, state.act, state.asked.f64(), state.cost, state.asks.f64()].enumerate() |output|:
                output[place] <- value

        # `at` holds the place of the concept gone to.
        handler static CalledConcepts(entry: void&, context: uintptr, at: mutable view[i64]) for ThinkingCaller:
            def concept(place: i64, cost: mutable view[f64]) -> i64:
                at[0] <- place
                asked(entry, context, 0, place, cost)

            def opinion(risks: mutable view[f64]) -> i64:
                asked(entry, context, 1, at[0], risks)

            def chances(output: mutable view[f64]) -> bool:
                asked(entry, context, 2, at[0], output) >= 0

            def settled() -> i64:
                asked_only(entry, context, 3, at[0])

            def bounds(state: ThinkingState&, output: mutable view[f64]) -> bool:
                values: mutable f64[7] = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
                row(state, values[:])
                told: i64 = asked(entry, context, 4, 0, values[:])
                for place in 0..<3 |output|:
                    output[place] <- values[place]
                told >= 0

            def asking(hypothesis: i64) -> i64:
                asked_only(entry, context, 5, hypothesis)

            def served(hypothesis: i64, left: f64, cost: mutable view[f64]) -> bool:
                cost[0] <- left
                asked(entry, context, 6, hypothesis, cost) >= 0

        def status(reason: ThinkingError) -> i32:
            match reason:
                ThinkingError.Rule: 280
                ThinkingError.Stopped: 281
                ThinkingError.Cost: 286
                ThinkingError.Risk: 287
                ThinkingError.Chances: 288
                ThinkingError.AskingCost: 286

        def thought(rule: ElisaAgentThinkingRule&, entry: void&, context: uintptr) -> ThinkingState error[ThinkingError] can[Memory.Allocate, Abort.Panic]:
            at: mutable i64[1] = [0]
            can ThinkingCaller with CalledConcepts(entry, context, at[:]):
                return try Deciding::think(ThinkingRule{wait: rule.wait, budget: rule.budget, rounds: rule.rounds, passes: rule.passes})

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
