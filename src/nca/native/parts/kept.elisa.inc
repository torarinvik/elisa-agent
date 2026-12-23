"""
Rules that are kept and tried at a place before one is fitted there (THEORY §82.7).

A rule kept more often is tried first, of those kept as often the one that asks more questions, and else the one kept
earlier. The rules are the caller's, numbered from 0 in the order in which they were first kept.
"""
include "./caller.elisa.inc"

struct KeptRules:
    memory: owned region
    # How often each was kept and how many questions it asks, and the order in which they are tried.
    times: mutable darray[i64] @memory
    asked: mutable darray[i64] @memory
    order: mutable darray[i64] @memory

module KeptParts:
    private:
        def before(kept: KeptRules&, one: i64, other: i64) -> bool can[Abort.Panic]:
            return kept.times[one] > kept.times[other] if kept.times[one] != kept.times[other]
            return kept.asked[one] > kept.asked[other] if kept.asked[one] != kept.asked[other]
            one < other

        # Whether the rule that a learner keeps under a number is right on all of these cases of its own.
        def right_on_all(learner: i64, rule: i64, cases: view[i64]) -> bool error[PartsError] can[PartsCaller, Abort.Panic]:
            for case in cases:
                return false if (try PartsAnswers::about(PartsQuestion.Right, learner, rule, learner, case, 0)) == 0
            true

    public:
        def opened() -> KeptRules can[Memory.Allocate]:
            region memory(4096)
            KeptRules{memory: move memory, times: [], asked: [], order: []}

        # Whether the order has every rule once, each before those that are tried after it.
        def ordered(kept: KeptRules&) -> bool can[Abort.Panic]:
            return false if kept.order.count != kept.times.count or any rule in kept.order where rule < 0 or rule >= kept.times.count.i64()
            all at in 1..<kept.order.count where before(kept, kept.order[at - 1], kept.order[at])

        # Counts a rule once more. The first time tells how many questions it asks.
        def keep(kept: mutable KeptRules&, rule: i64, asked: i64) -> void error[PartsError] can[Memory.Allocate, Abort.Panic]:
            raise PartsError.Malformed if rule < 0 or rule > kept.times.count.i64() or asked < 0
            if rule == kept.times.count.i64():
                kept.times.push(0)
                kept.asked.push(asked)
                kept.order.push(rule)
            kept.times[rule] <- kept.times[rule] + 1
            _ = |kept|
                at: usize =
                    while kept.order[at] != rule |at: usize = 0| -> at:
                        at <- at + 1
                for place in 0..<at |kept|:
                    return if not before(kept, rule, kept.order[at - 1 - place])
                    kept.order[at - place] <- kept.order[at - 1 - place]
                    kept.order[at - 1 - place] <- rule

        # Keeps under `rule` the first kept rule that is right on all cases of a place, and says whether there is one.
        def tried(kept: KeptRules&, learner: i64, rule: i64, place: i64, cases: view[i64]) -> bool error[PartsError] can[PartsCaller, Abort.Panic]:
            for one in kept.order:
                _ = try PartsAnswers::about(PartsQuestion.Bind, learner, rule, place, one, 0)
                return true if try right_on_all(learner, rule, cases)
            false
