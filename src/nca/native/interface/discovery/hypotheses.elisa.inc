"""
The C interface of hypotheses and of tests that tell them apart (THEORY §65.3, §87.4 to §87.6, `hypotheses/`).

The host numbers its tests and outcomes from 0 to below 2^31. `hypotheses_propose` keeps a rule, which foretells
`outcomes[i]` for `tests[i]`, and numbers the rules from 0. `hypotheses_show` keeps what a test showed; `kept` gets the
outcome that is kept for it, which is the earlier one where the test showed another before. `hypotheses_refuting` gives the
first test shown whose outcome a rule denies, or -1 for an open rule.

`hypotheses_next` gives the place of the test that splits the open rules best, or -1. `hypotheses_foretell` gives the outcomes
that open rules foretell for a test, how many of them do, and in `count` how many outcomes there are; status 87 says that
they do not fit. `hypotheses_gains` gives by how much each test raises the chance of the right outcome for `wanted`, and
something below 0 for a test that was shown or refused, of which not all of these rules speak or that tells none apart.
`hypotheses_refuse` leaves a test out of that.
"""
include "../handles.elisa.inc"
include "../../hypotheses/keeping.elisa.inc"

module HypothesisInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200

        def shown(book: mutable HypothesisBook&, test: i64, outcome: i64, kept: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            catch Hypotheses::show(book, test, outcome):
                before:
                    kept[0] <- before
                    Success
                error _: Malformed

        def proposed(book: mutable HypothesisBook&, tests: view[i64], outcomes: view[i64], rule: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            catch Hypotheses::propose(book, tests, outcomes):
                number:
                    rule[0] <- number
                    Success
                error _: Malformed

        def refused(book: mutable HypothesisBook&, test: i64) -> i32 can[Memory.Allocate, Abort.Panic]:
            catch Hypotheses::refuse(book, test):
                _: Success
                error _: Malformed

        def refuted(book: HypothesisBook&, rule: i64, test: mutable view[i64]) -> i32 can[Abort.Panic]:
            catch Hypotheses::refuting(book, rule):
                found:
                    test[0] <- found
                    Success
                error _: Malformed

        def split(told: view[i64], outcomes: mutable view[i64], rules: mutable view[i64], count: mutable view[i64]) -> i32 can[Abort.Panic]:
            count[0] <- told.len.i64() / 2
            return Small if outcomes.len < told.len / 2 or rules.len < told.len / 2
            for place in 0..<told.len / 2 |outcomes, rules| -> Success:
                outcomes[place] <- told[2 * place]
                rules[place] <- told[2 * place + 1]

        def weighed(gained: view[f64], gains: mutable view[f64]) -> i32 can[Abort.Panic]:
            for place, gain in gained.enumerate() |gains| -> Success:
                gains[place] <- gain

    public:
        def open(book: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book.len != 1
            Handles::settled[HypothesisBook](Hypotheses::opened(), book)

        def close(book: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HypothesisBook](book)

        def show(book: uintptr, test: i64, outcome: i64, kept: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or kept.len != 1
            shown(Handles::at[HypothesisBook](book), test, outcome, kept)

        def propose(book: uintptr, tests: view[i64], outcomes: view[i64], rule: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or rule.len != 1
            proposed(Handles::at[HypothesisBook](book), tests, outcomes, rule)

        def refuting(book: uintptr, rule: i64, test: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or test.len != 1
            refuted(Handles::at[HypothesisBook](book), rule, test)

        def refuse(book: uintptr, test: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0
            refused(Handles::at[HypothesisBook](book), test)

        def next(book: uintptr, tests: view[i64], place: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or place.len != 1
            place[0] <- Hypotheses::next_test(Handles::at[HypothesisBook](book), tests)
            Success

        def foretell(book: uintptr, test: i64, outcomes: mutable view[i64], rules: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            told: darray[i64] = Hypotheses::foretell(Handles::at[HypothesisBook](book), test)
            split(told[:], outcomes, rules, count)

        def gains(book: uintptr, wanted: i64, tests: view[i64], gains: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or gains.len != tests.len
            gained: darray[f64] = Hypotheses::gains(Handles::at[HypothesisBook](book), wanted, tests)
            weighed(gained[:], gains)

export fn elisa_agent_hypotheses_open(book: mutable view[uintptr]) -> i32 = HypothesisInterface::open
export fn elisa_agent_hypotheses_close(book: uintptr) -> void = HypothesisInterface::close
export fn elisa_agent_hypotheses_show(book: uintptr, test: i64, outcome: i64, kept: mutable view[i64]) -> i32 = HypothesisInterface::show
export fn elisa_agent_hypotheses_propose(book: uintptr, tests: view[i64], outcomes: view[i64], rule: mutable view[i64]) -> i32 = HypothesisInterface::propose
export fn elisa_agent_hypotheses_refuting(book: uintptr, rule: i64, test: mutable view[i64]) -> i32 = HypothesisInterface::refuting
export fn elisa_agent_hypotheses_refuse(book: uintptr, test: i64) -> i32 = HypothesisInterface::refuse
export fn elisa_agent_hypotheses_next(book: uintptr, tests: view[i64], place: mutable view[i64]) -> i32 = HypothesisInterface::next
export fn elisa_agent_hypotheses_foretell(book: uintptr, test: i64, outcomes: mutable view[i64], rules: mutable view[i64], count: mutable view[i64]) -> i32 = HypothesisInterface::foretell
export fn elisa_agent_hypotheses_gains(book: uintptr, wanted: i64, tests: view[i64], gains: mutable view[f64]) -> i32 = HypothesisInterface::gains
