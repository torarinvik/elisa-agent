"""
The C interface of learning which ways of answering go with which signs (THEORY §82.16–82.23).

Parts, slots, contexts, pieces and signs are the caller's, numbered from 0 in the order in which they are named. A part has
a slot and perhaps a context, or -1, each an old one or the next; it may name the expert of its ways (`leads`), and it is
made of pieces, each believed at first by the number given for it.

Cases stand one after another. `shown` has the signs of each, up to the case's entry of `sign_ends`; `parts` has the parts of
each way, up to the way's entry of `way_ends`; `values` has the value that each way gives, -1 for none; and `case_ends` tells
where the ways of each case end. `right` has the right value of each case, or less than 0 where no way gives it. `learn`
adds cases, shares all credit anew and tells in `reached` how many of them some way reached. `settle` shares credit until it
rests and tells how many rounds that took.

`weigh` gives the belief in each way proposed for one case, and `say` the first way of the value believed most, or -1. Of
values believed alike the largest is said, where giving none counts as `silent`. `believe` gives the belief in each of some
parts in a case showing some signs, not made to sum to one. A sign that no case showed is -1. `forget` lets go what was
named after the first of each kind, of which no case was learned.

Status 20 says that lengths or numbers do not belong together or were never given, and 230 that a number of the rule, a hold
or a first belief is out of range.
"""
include "../../signs/learner.elisa.inc"
include "../handles.elisa.inc"

struct ElisaAgentSignRule layout(c):
    # How often credit is shared anew, how often at most where shares still move by more than `settled`, and how many cases a
    # choice among holds is judged on.
    rounds: i64
    most: i64
    sample: i64
    settled: f64
    # What a part is left with by a case in which it failed.
    unseen: f64
    # The chance before any case that a sign holds one part of a slot, and whether it is learned from the cases.
    prior: f64
    fitted: u32
    # Whether parts are counted under contexts.
    contexts: u32

module SignInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Range: i32 = 230
        const Unreached: i64 = -2

        # Whether the ends of rows never fall and the last is where the values end.
        def rowed(count: usize, ends: view[i64]) -> bool can[Abort.Panic]:
            for end in ends |last: i64 = 0| -> last == count.i64():
                return false if end < last or end > count.i64()
                last <- end

        def rows(values: view[i64], ends: view[i64]) -> NumberRows can[Memory.Allocate]:
            NumberRows{values: values.clone(), ends: ends.clone()}

        # One case that is asked about.
        def asked(shown: view[i64], parts: view[i64], way_ends: view[i64], values: view[i64], silent: i64) -> SignBoards can[Memory.Allocate]:
            SignBoards{signs: NumberRows{values: shown.clone(), ends: [shown.len.i64()]}, ways: rows(parts, way_ends), values: values.clone(), ends: [values.len.i64()], right: [Unreached], nothing: [silent]}

        def write_weights(learner: SignLearner&, boards: SignBoards&, weights: mutable view[f64]) -> void error[SignError] can[Memory.Allocate, Abort.Panic]:
            found: darray[f64] = try SignLearning::weights(learner, boards, false)
            for way, weight in found.enumerate() |weights|:
                weights[way] <- weight

    public:
        def open(rule: ElisaAgentSignRule&, holds: view[f64], signs: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs.len != 1
            read: SignRule = SignRule{rounds: rule.rounds, most: rule.most, settled: rule.settled, unseen: rule.unseen, prior: rule.prior, fitted: rule.fitted != 0, sample: rule.sample}
            catch SignLearning::opened(read, rule.contexts != 0, holds):
                learner: Handles::settled[SignLearner](learner, signs)
                error _: Range

        def close(signs: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[SignLearner](signs)

        def add_piece(signs: uintptr, first: f64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0
            return Range if not (first >= 0.0) or first - first != 0.0
            SignLearning::add_piece(Handles::at[SignLearner](signs), first)
            Success

        def add_part(signs: uintptr, slot: i64, context: i64, leads: u32, pieces: view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0
            catch SignLearning::add_part(Handles::at[SignLearner](signs), slot, context, leads != 0, pieces):
                _: Success
                error _: Shape

        def forget(signs: uintptr, parts: i64, pieces: i64, slots: i64, contexts: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0
            catch SignLearning::forget(Handles::at[SignLearner](signs), parts, pieces, slots, contexts):
                _: Success
                error _: Shape

        def learn(signs: uintptr, shown: view[i64], sign_ends: view[i64], parts: view[i64], way_ends: view[i64], values: view[i64], case_ends: view[i64], right: view[i64], reached: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0 or reached.len != 1 or not rowed(shown.len, sign_ends) or not rowed(parts.len, way_ends) or any sign in shown where sign < 0
            boards: SignBoards = SignBoards{signs: rows(shown, sign_ends), ways: rows(parts, way_ends), values: values.clone(), ends: case_ends.clone(), right: right.clone(), nothing: [SignCase::Silent for _ in case_ends]}
            catch SignLearning::learn(Handles::at[SignLearner](signs), &boards):
                count:
                    reached[0] <- count
                    Success
                error _: Shape

        def settle(signs: uintptr, rounds: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0 or rounds.len != 1
            rounds[0] <- SignLearning::settle(Handles::at[SignLearner](signs))
            Success

        def weigh(signs: uintptr, shown: view[i64], parts: view[i64], way_ends: view[i64], values: view[i64], weights: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0 or weights.len != values.len or not rowed(parts.len, way_ends) or any sign in shown where sign < -1
            boards: SignBoards = asked(shown, parts, way_ends, values, SignCase::Silent)
            catch write_weights(Handles::at[SignLearner](signs), &boards, weights):
                _: Success
                error _: Shape

        def say(signs: uintptr, shown: view[i64], parts: view[i64], way_ends: view[i64], values: view[i64], silent: i64, way: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0 or way.len != 1 or not rowed(parts.len, way_ends) or any sign in shown where sign < -1
            boards: SignBoards = asked(shown, parts, way_ends, values, silent)
            catch SignLearning::say(Handles::at[SignLearner](signs), &boards):
                said:
                    way[0] <- said
                    Success
                error _: Shape

        def believe(signs: uintptr, shown: view[i64], parts: view[i64], beliefs: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if signs == 0 or beliefs.len != parts.len or any sign in shown where sign < -1
            return Shape if any part in parts where not SignLearning::named(Handles::at[SignLearner](signs), part)
            for at, part in parts.enumerate() |beliefs| -> Success:
                beliefs[at] <- SignLearning::belief(Handles::at[SignLearner](signs), part, shown)

export fn elisa_agent_signs_open(rule: ElisaAgentSignRule&, holds: view[f64], signs: mutable view[uintptr]) -> i32 = SignInterface::open
export fn elisa_agent_signs_close(signs: uintptr) -> void = SignInterface::close
export fn elisa_agent_signs_add_piece(signs: uintptr, first: f64) -> i32 = SignInterface::add_piece
export fn elisa_agent_signs_add_part(signs: uintptr, slot: i64, context: i64, leads: u32, pieces: view[i64]) -> i32 = SignInterface::add_part
export fn elisa_agent_signs_forget(signs: uintptr, parts: i64, pieces: i64, slots: i64, contexts: i64) -> i32 = SignInterface::forget
export fn elisa_agent_signs_learn(signs: uintptr, shown: view[i64], sign_ends: view[i64], parts: view[i64], way_ends: view[i64], values: view[i64], case_ends: view[i64], right: view[i64], reached: mutable view[i64]) -> i32 = SignInterface::learn
export fn elisa_agent_signs_settle(signs: uintptr, rounds: mutable view[i64]) -> i32 = SignInterface::settle
export fn elisa_agent_signs_weigh(signs: uintptr, shown: view[i64], parts: view[i64], way_ends: view[i64], values: view[i64], weights: mutable view[f64]) -> i32 = SignInterface::weigh
export fn elisa_agent_signs_say(signs: uintptr, shown: view[i64], parts: view[i64], way_ends: view[i64], values: view[i64], silent: i64, way: mutable view[i64]) -> i32 = SignInterface::say
export fn elisa_agent_signs_believe(signs: uintptr, shown: view[i64], parts: view[i64], beliefs: mutable view[f64]) -> i32 = SignInterface::believe
