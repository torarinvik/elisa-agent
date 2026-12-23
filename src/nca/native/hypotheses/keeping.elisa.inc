"""
Hypotheses, each a rule that foretells the outcomes of tests, and what tests showed (THEORY §65.3, §87.4 to §87.6).

Tests, outcomes and rules have numbers from 0. A rule is refuted by the first test shown whose outcome it denies, and stays
so. Tests are weighed over the open rules, all alike likely.
"""
include "std:collections.elisa"
include "../planner/rows.elisa.inc"

error HypothesisError:
    # A number is outside what it may be, or a rule speaks twice of a test.
    Malformed

struct HypothesisBook:
    memory: owned region
    # The tests shown in their order, what each showed, and where each stands in that order.
    tests: mutable darray[i64] @memory
    outcomes: mutable darray[i64] @memory
    places: mutable NumberMap @memory
    # The tests and the outcomes of each rule, and the outcome under the rule and the test together.
    spoken: mutable NumberRows @memory
    foretold: mutable NumberRows @memory
    said: mutable NumberMap @memory
    # For each rule the place of the test that refutes it, or -1.
    refuting: mutable darray[i64] @memory
    # Tests that are not to be asked for again.
    refused: mutable NumberMap @memory
    # The address of the entry that is kept next.
    following: mutable i64

module Hypotheses:
    private:
        const Bound: i64 = 2147483648

        def numbers(values: view[i64]) -> bool can[Abort.Panic]:
            not (any value in values where value < 0 or value >= Bound)

        def together(first: i64, second: i64) -> i64:
            first * Bound + second

        # The outcome that a rule foretells, or -1 where it does not speak of the test.
        def foretold(book: HypothesisBook&, rule: i64, test: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&book.said, together(rule, test), -1)

        def twice(tests: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            for test in tests |met: NumberMap = NumberMaps::empty(), twice: bool = false| -> twice:
                twice <- twice or NumberMaps::holds(&met, test)
                NumberMaps::put(&met, test, 0)

        def told_apart(outcomes: view[i64]) -> bool can[Abort.Panic]:
            any outcome in outcomes where outcome != outcomes[0]

        # The most times that a number comes among sorted ones.
        def most_alike(sorted: view[i64]) -> i64 can[Abort.Panic]:
            for place, value in sorted.enumerate() |run: i64 = 0, most: i64 = 0| -> most:
                run <- run + 1 if place > 0 and sorted[place - 1] == value else 1
                most <- run if run > most else most

        # The outcomes that rules foretell for a test, or none where one of them does not speak of it.
        def column(book: HypothesisBook&, rules: view[i64], test: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for rule in rules |outcomes: darray[i64] = []| -> outcomes:
                outcome: i64 = foretold(book, rule, test)
                if outcome < 0:
                    outcomes.clear()
                    break
                outcomes.push(outcome)

        def ascending(left: i64, right: i64) -> bool:
            left < right

        def sorted(values: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            ordered: mutable darray[i64] = values.clone()
            sort[i64](ordered, ascending)
            ordered

        # The most times that a pair comes among those of its first number, summed over the first numbers of sorted pairs.
        def right_of(pairs: view[i64]) -> i64 can[Abort.Panic]:
            for place, pair in pairs.enumerate() |total: i64 = 0, best: i64 = 0, run: i64 = 0| -> total:
                best <- 0 if place > 0 and pairs[place - 1] / Bound != pair / Bound else best
                run <- run + 1 if place > 0 and pairs[place - 1] == pair else 1
                total, best <- (total + run - best, run) if run > best else (total, best)

        # How many rules are right when after each outcome of a test the answer of most rules left is given.
        def right_after(shown: view[i64], answers: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            pairs: darray[i64] = [together(outcome, answers[rule]) for rule, outcome in shown.enumerate()]
            right_of(sorted(pairs[:])[:])

        # The open rules that speak of a test.
        def speaking(book: HypothesisBook&, test: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [rule.i64() for rule, refuting in book.refuting.enumerate() if refuting < 0 and foretold(book, rule.i64(), test) >= 0]

        # The place of the first test shown whose outcome is denied, or -1.
        def denied_at(book: HypothesisBook&, tests: view[i64], outcomes: view[i64]) -> i64 can[Abort.Panic]:
            for at, test in tests.enumerate() |first: i64 = -1| -> first:
                place: i64 = NumberMaps::found(&book.places, test, -1) if test >= 0 else -1
                first <- place if place >= 0 and book.outcomes[place] != outcomes[at] and (first < 0 or place < first) else first

        def gain(book: HypothesisBook&, rules: view[i64], answers: view[i64], now: i64, test: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            return -1.0 if NumberMaps::holds(&book.places, test) or NumberMaps::holds(&book.refused, test)
            shown: darray[i64] = column(book, rules, test)
            return -1.0 if shown.count == 0 or not told_apart(shown[:])
            (right_after(shown[:], answers) - now).f64() / rules.len.f64()

    public:
        def opened() -> HypothesisBook can[Memory.Allocate]:
            region memory(4096)
            HypothesisBook{memory: move memory, tests: [], outcomes: [], places: NumberMaps::empty(), spoken: Rows::empty(), foretold: Rows::empty(), said: NumberMaps::empty(), refuting: [], refused: NumberMaps::empty(), following: 0}

        # What a test showed, or -1.
        def shown_outcome(book: HypothesisBook&, test: i64) -> i64 can[Abort.Panic]:
            return -1 if test < 0
            place: i64 = NumberMaps::found(&book.places, test, -1)
            book.outcomes[place] if place >= 0 else -1

        # Keeps what a test showed. The outcome kept for it, which is another where the test showed another before.
        def show(book: mutable HypothesisBook&, test: i64, outcome: i64) -> i64 error[HypothesisError] can[Memory.Allocate, Abort.Panic]:
            raise HypothesisError.Malformed if test < 0 or test >= Bound or outcome < 0 or outcome >= Bound
            return shown_outcome(book, test) if NumberMaps::holds(&book.places, test)
            for rule in 0..<book.refuting.count |book|:
                said: i64 = foretold(book, rule.i64(), test)
                book.refuting[rule] <- book.tests.count.i64() if book.refuting[rule] < 0 and said >= 0 and said != outcome else book.refuting[rule]
            NumberMaps::put(&book.places, test, book.tests.count.i64())
            book.tests.push(test)
            book.outcomes.push(outcome)
            outcome

        # Keeps a rule and gives its number.
        def propose(book: mutable HypothesisBook&, tests: view[i64], outcomes: view[i64]) -> i64 error[HypothesisError] can[Memory.Allocate, Abort.Panic]:
            raise HypothesisError.Malformed if tests.len != outcomes.len or not numbers(tests) or not numbers(outcomes) or twice(tests)
            rule: i64 = book.refuting.count.i64()
            for at, test in tests.enumerate() |book|:
                NumberMaps::put(&book.said, together(rule, test), outcomes[at])
            Rows::add(&book.spoken, tests)
            Rows::add(&book.foretold, outcomes)
            book.refuting.push(denied_at(book, tests, outcomes))
            rule

        # Whether what was shown denies a rule that need not be kept. A number below 0 is a test never shown or an outcome never
        # met.
        def denied(book: HypothesisBook&, tests: view[i64], outcomes: view[i64]) -> bool error[HypothesisError] can[Abort.Panic]:
            raise HypothesisError.Malformed if tests.len != outcomes.len
            denied_at(book, tests, outcomes) >= 0

        # Whether a rule kept foretells just these outcomes.
        def same(book: HypothesisBook&, rule: i64, tests: view[i64], outcomes: view[i64]) -> bool error[HypothesisError] can[Abort.Panic]:
            raise HypothesisError.Malformed if rule < 0 or rule >= book.refuting.count.i64() or tests.len != outcomes.len or not numbers(tests)
            Rows::size(&book.spoken, rule) == tests.len.i64() and not (any place in 0..<tests.len where foretold(book, rule, tests[place]) != outcomes[place])

        # The test shown that refutes a rule, or -1 where it is open.
        def refuting(book: HypothesisBook&, rule: i64) -> i64 error[HypothesisError] can[Abort.Panic]:
            raise HypothesisError.Malformed if rule < 0 or rule >= book.refuting.count.i64()
            book.tests[book.refuting[rule]] if book.refuting[rule] >= 0 else -1

        def open_rules(book: HypothesisBook&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [rule.i64() for rule, refuting in book.refuting.enumerate() if refuting < 0]

        # Leaves a test out of those worth making.
        def refuse(book: mutable HypothesisBook&, test: i64) -> void error[HypothesisError] can[Memory.Allocate, Abort.Panic]:
            raise HypothesisError.Malformed if test < 0 or test >= Bound
            NumberMaps::put(&book.refused, test, 1)

        # The place of the test not yet shown that splits the open rules best, the first of those that tie, or -1 where none
        # of which they all speak tells two of them apart. A test below 0 is one that no rule speaks of.
        def next_test(book: HypothesisBook&, tests: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            rules: darray[i64] = open_rules(book)
            for place, test in tests.enumerate() |best: i64 = -1, least: i64 = rules.count.i64()| -> best:
                continue if test < 0 or test >= Bound or NumberMaps::holds(&book.places, test)
                largest: i64 =
                    shown: darray[i64] = column(book, rules[:], test)
                    continue if shown.count == 0
                    most_alike(sorted(shown[:])[:])
                best, least <- (place.i64(), largest) if largest < least else (best, least)

        # The outcomes that open rules foretell for a test in the order in which they come, each with how many foretell it.
        def foretell(book: HypothesisBook&, test: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if test < 0 or test >= Bound
            rules: darray[i64] = speaking(book, test)
            for rule in rules |told: darray[i64] = [], places: NumberMap = NumberMaps::empty()| -> told:
                outcome: i64 = foretold(book, rule, test)
                place: i64 = NumberMaps::found(&places, outcome, -1)
                if place >= 0:
                    told[place] <- told[place] + 1
                else:
                    NumberMaps::put(&places, outcome, told.count.i64() + 1)
                    told.push(outcome)
                    told.push(1)

        # The share of the rules behind each outcome that `foretell` gave.
        def shares(told: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            every: i64 =
                for place in 0..<told.len / 2 |sum: i64 = 0| -> sum:
                    sum <- sum + told[2 * place + 1]
            [told[2 * place + 1].f64() / every.f64() for place in 0..<told.len / 2]

        # By how much each test raises the chance of the right outcome for `wanted`, over the open rules that speak of that.
        # Below 0 for a test that was shown or refused, that some of them do not speak of, or that tells none apart.
        def gains(book: HypothesisBook&, wanted: i64, tests: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            return [-1.0 for _ in tests] if wanted < 0 or wanted >= Bound
            rules: darray[i64] = speaking(book, wanted)
            answers: darray[i64] = [foretold(book, rule, wanted) for rule in rules]
            now: i64 = most_alike(sorted(answers[:])[:])
            [(-1.0 if test < 0 or test >= Bound else gain(book, rules[:], answers[:], now, test)) for test in tests]
