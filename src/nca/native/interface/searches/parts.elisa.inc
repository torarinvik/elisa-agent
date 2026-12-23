"""
The C interface of learning answers by their parts and passing the parts between learners (THEORY §82,
`parts/learner.elisa.inc` and `parts/exchange.elisa.inc`).

The caller holds the cases and the rules and numbers its learners, places, cases, kept rules and what is met from 0, places
and cases alike for all learners. It says what a call needs to know through

    int64_t ask(uintptr_t context, int64_t question, int64_t learner, int64_t rule, int64_t other, const int64_t *cases, size_t count)

`learner` is the name that the learner was opened with. A learner's rules have numbers of its own: 0 for the rule of whole
answers, 2 + 2p for the rule fitted at place p and 3 + 2p for one taken there; a rule replaces the one that had its number.
An answer below 0 ends the call with status 202. The questions are

    0   Fit the rule of the place `other` to `cases` and keep it as `rule`. Place -1 stands for whole answers, whose cases
        are all those the learner was given. Answer 0.
    1   How many questions does `rule` ask?
    2   Is `rule` right on the case `cases[0]` of the learner `other`? 1 or 0.
    3   Is the answer held in the case `other` right in the case `cases[0]`? 1 or 0.
    4   Keep as `rule` the rule `cases[0]` of the learner `other`. Answer 0.
    5   Keep as `rule` the kept rule `cases[0]` as the rule of the place `other`. Answer 0.
    6   What is the number of what was met in the case `cases[0]`?

`parts_learn` gives a learner so many more whole answers and the cases that they are at their places. `parts_offer` shows it
a part: rule `rule` of the learner `learner`, made from `cases` cases and asking `asked` questions, by the peer `peer` or -1.
It is taken if it is right on all that is held at its place and has more behind it than the part used there. `counts` then
has 1 if it was taken, and how many cases it was wrong on, which are in `wrong`; no more are looked for than fit there.
`parts_challenge` holds cases that a peer sent back. `parts_exchange` lets learners show each other their parts, by a rule
whose `rounds` may be -1 for no limit, and writes how many parts were shown and how many cases were sent back. With
`recording`, the learners count how many of each other's parts were right, and know each other by their places in the list.

`parts_used` says how to answer where something was met, by its number or -1 if it is in no case: for each place three
numbers, the place, the rule to ask or -1, and else the case whose answer stands there. `counts` has how many numbers there
are and whether the answer is to be made of these at all or is that of rule 0; if `rows` is too small, the status is 87.

Rules that recur may be kept, and are then tried at a place before one is fitted: `kept_keep` counts the next rule, or one
kept before once more. A call takes 0 where there are none.
"""
include "../handles.elisa.inc"
include "../../parts/exchange.elisa.inc"

struct ElisaAgentOfferedPart layout(c):
    learner: i64
    rule: i64
    cases: i64
    asked: i64
    peer: i64

struct ElisaAgentExchangeRule layout(c):
    # The most cases sent back with one part, and the most times that all parts are shown.
    most: i64
    rounds: i64
    recording: u32
    # Whether only the part from most cases is shown at each place, which the others then take.
    leading: u32

module PartsInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        handler static CalledParts(entry: void&, context: uintptr) for PartsCaller:
            # Places and cases have the same numbers for all learners.
            def ask(question: i64, learner: i64, rule: i64, other: i64, cases: view[i64]) -> i64:
                if question >= PartsQuestion.Place.i64():
                    cases[0]
                else:
                    nothing: i64 = 0
                    words: i64& = &cases[0] if cases.len > 0 else &nothing
                    entry.call_as[fn(uintptr, i64, i64, i64, i64, i64&, usize) -> i64](context, question, learner, rule, other, words, cases.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def status(reason: PartsError) -> i32:
            match reason:
                PartsError.Malformed: Malformed
                PartsError.Stopped: Stopped

        def learnt(learner: uintptr, kept: KeptRules&, answers: i64, places: view[i64], cases: view[i64], ask: void&, context: uintptr) -> void error[PartsError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try PartLearning::hold(Handles::at[PartLearner](learner), answers, places, cases)
            can PartsCaller with CalledParts(ask, context):
                try PartLearning::fit(Handles::at[PartLearner](learner), kept)

        def challenged(learner: uintptr, kept: KeptRules&, place: i64, cases: view[i64], ask: void&, context: uintptr) -> void error[PartsError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can PartsCaller with CalledParts(ask, context):
                try PartLearning::challenge(Handles::at[PartLearner](learner), kept, place, cases)

        def offered(learner: uintptr, place: i64, part: ElisaAgentOfferedPart&, most: usize, ask: void&, context: uintptr) -> bool error[PartsError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can PartsCaller with CalledParts(ask, context):
                return try PartLearning::offer(Handles::at[PartLearner](learner), place, OfferedPart{learner: part.learner, rule: part.rule, cases: part.cases, asked: part.asked, peer: part.peer}, most)

        # `nothing` is what a learner without kept rules tries.
        def exchanged(learners: view[uintptr], kept: view[uintptr], nothing: KeptRules&, rule: ElisaAgentExchangeRule&, ask: void&, context: uintptr) -> ExchangeCounts error[PartsError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            tried: darray[uintptr] = [kept[at] if kept.len > 0 and kept[at] != 0 else (nothing.cast[uintptr] can Unsafe.PointerCast) for at in 0..<learners.len]
            peers: darray[i64] = [(pair % learners.len).i64() for pair in 0..<learners.len * learners.len]
            team: PartTeam = PartTeam{learners: learners, kept: tried[:], peers: peers[:]}
            wanted: ExchangeRule = ExchangeRule{most: rule.most, rounds: rule.rounds, recording: rule.recording != 0, leading: rule.leading != 0}
            can PartsCaller with CalledParts(ask, context):
                return try PartExchange::exchanged(&team, &wanted)

        def opened_with(name: i64, places: usize) -> PartLearner can[Memory.Allocate, Abort.Panic]:
            learner: mutable PartLearner = PartLearning::opened(name)
            for place in 0..<places |learner|:
                catch PartLearning::add_place(&learner, place):
                    _: pass
                    error _: pass
            move learner

    public:
        def open(name: i64, places: usize, learner: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner.len != 1
            return Malformed if name < 0 or places >= 2147483648
            Handles::settled[PartLearner](opened_with(name, places), learner)

        def close(learner: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[PartLearner](learner)

        def open_kept(kept: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if kept.len != 1
            Handles::settled[KeptRules](KeptParts::opened(), kept)

        def close_kept(kept: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[KeptRules](kept)

        def keep(kept: uintptr, rule: i64, asked: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if kept == 0
            catch KeptParts::keep(Handles::at[KeptRules](kept), rule, asked):
                _: Success
                error reason: status(reason)

        def learn(learner: uintptr, kept: uintptr, answers: i64, places: view[i64], cases: view[i64], ask: uintptr, context: uintptr) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if learner == 0 or ask == 0
            nothing: KeptRules = KeptParts::opened()
            catch learnt(learner, (Handles::at[KeptRules](kept) if kept != 0 else &nothing), answers, places, cases, (ask.cast[void&] can Unsafe.PointerCast), context):
                _: Success
                error reason: status(reason)

        def challenge(learner: uintptr, kept: uintptr, place: i64, cases: view[i64], ask: uintptr, context: uintptr) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if learner == 0 or ask == 0
            nothing: KeptRules = KeptParts::opened()
            catch challenged(learner, (Handles::at[KeptRules](kept) if kept != 0 else &nothing), place, cases, (ask.cast[void&] can Unsafe.PointerCast), context):
                _: Success
                error reason: status(reason)

        def offer(learner: uintptr, place: i64, part: ElisaAgentOfferedPart&, ask: uintptr, context: uintptr, wrong: mutable view[i64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if learner == 0 or ask == 0 or wrong.len == 0 or counts.len != 2
            catch offered(learner, place, part, wrong.len, (ask.cast[void&] can Unsafe.PointerCast), context):
                taken:
                    counts[0] <- 1 if taken else 0
                    counts[1] <- Handles::at[PartLearner](learner).wrong.count.i64()
                    for at, case in Handles::at[PartLearner](learner).wrong.enumerate() |wrong|:
                        wrong[at] <- case
                    Success
                error reason: status(reason)

        def used(learner: uintptr, met: i64, rows: mutable view[i64], counts: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner == 0 or counts.len != 2
            told: darray[i64] = PartLearning::used(Handles::at[PartLearner](learner), met)
            counts[0] <- told.count
            counts[1] <- 1 if PartLearning::by_parts(Handles::at[PartLearner](learner)) else 0
            return Small if rows.len < told.count
            for at, number in told.enumerate() |rows|:
                rows[at] <- number
            Success

        def believed(learner: uintptr, peer: i64, share: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner == 0 or share.len != 1
            share[0] <- PartLearning::believed(Handles::at[PartLearner](learner), peer)
            Success

        def exchange(learners: view[uintptr], kept: view[uintptr], rule: ElisaAgentExchangeRule&, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or counts.len != 2 or (kept.len != 0 and kept.len != learners.len) or any learner in learners where learner == 0
            nothing: KeptRules = KeptParts::opened()
            catch exchanged(learners, kept, &nothing, rule, (ask.cast[void&] can Unsafe.PointerCast), context):
                told:
                    counts[0] <- told.parts
                    counts[1] <- told.cases
                    Success
                error reason: status(reason)

export type ElisaAgentOfferedPart
export type ElisaAgentExchangeRule
export fn elisa_agent_parts_open(name: i64, places: usize, learner: mutable view[uintptr]) -> i32 = PartsInterface::open
export fn elisa_agent_parts_close(learner: uintptr) -> void = PartsInterface::close
export fn elisa_agent_kept_open(kept: mutable view[uintptr]) -> i32 = PartsInterface::open_kept
export fn elisa_agent_kept_close(kept: uintptr) -> void = PartsInterface::close_kept
export fn elisa_agent_kept_keep(kept: uintptr, rule: i64, asked: i64) -> i32 = PartsInterface::keep
export fn elisa_agent_parts_learn(learner: uintptr, kept: uintptr, answers: i64, places: view[i64], cases: view[i64], ask: uintptr, context: uintptr) -> i32 = PartsInterface::learn
export fn elisa_agent_parts_challenge(learner: uintptr, kept: uintptr, place: i64, cases: view[i64], ask: uintptr, context: uintptr) -> i32 = PartsInterface::challenge
export fn elisa_agent_parts_offer(learner: uintptr, place: i64, part: ElisaAgentOfferedPart&, ask: uintptr, context: uintptr, wrong: mutable view[i64], counts: mutable view[i64]) -> i32 = PartsInterface::offer
export fn elisa_agent_parts_used(learner: uintptr, met: i64, rows: mutable view[i64], counts: mutable view[usize]) -> i32 = PartsInterface::used
export fn elisa_agent_parts_believed(learner: uintptr, peer: i64, share: mutable view[f64]) -> i32 = PartsInterface::believed
export fn elisa_agent_parts_exchange(learners: view[uintptr], kept: view[uintptr], rule: ElisaAgentExchangeRule&, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 = PartsInterface::exchange
