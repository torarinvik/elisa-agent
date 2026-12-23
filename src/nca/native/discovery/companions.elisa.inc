"""
Companions that tell apart what a feature leaves together (THEORY §36.45, §36.47, §36.70).

A feature with some companions gives a case the key of all that they say. Such a key is worth on how many cases the label that
it has most often is the right one.
"""
include "std:collections.elisa"
include "./corrections.elisa.inc"

error CompanionError:
    # A limit is not positive, or keys and labels do not fit together.
    Malformed
    # The caller could not go on, or gave a number that is not below that of the cases.
    Stopped

effect CompanionCaller:
    # Writes what a companion says of every case, as numbers below that of the cases, the same for the same answers. 1, or
    # less than 0 to stop.
    def observe(companion: i64, answers: mutable view[i64]) -> i64

struct CompanionRule:
    companions: i64
    # How many companions are taken together, how many sets of them are tried, and how many are wanted, all at most.
    together: i64
    tried: i64
    wanted: i64
    # Whether companions are observed only when a set has them, and the search ends with as many perfect sets as are wanted.
    early: bool

# What companions said, a row of answers for each that was observed: `rows` has where it begins, or -1.
struct CompanionAnswers:
    rows: mutable darray[i64]
    answers: mutable darray[i64]

# Sets of companions with what each is worth.
struct WorthySets:
    sets: mutable NumberRows
    worths: mutable darray[i64]

struct WorthySet:
    number: i64
    worth: i64

module Companions:
    private:
        def observe(held: mutable CompanionAnswers&, companion: i64, cases: usize) -> void error[CompanionError] can[CompanionCaller, Memory.Allocate, Abort.Panic]:
            return if held.rows[companion] >= 0
            answers: mutable darray[i64] = [-1 for _ in 0..<cases]
            _ = |held, answers|
                raise CompanionError.Stopped if CompanionCaller.observe(companion, answers[:]) < 0
                raise CompanionError.Stopped if any answer in answers[:] where answer < 0 or answer >= cases.i64()
                held.rows[companion] <- held.answers.count.i64()
                held.answers.extend(answers[:])

        # The keys that cases have by two numbers each: equal pairs alike, by numbers below that of the cases.
        def joined(keys: view[i64], answers: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for case, key in keys.enumerate() |numbers: NumberMap = NumberMaps::empty(), pairs: darray[i64] = []| -> pairs:
                pairs.push(pair_number(&numbers, key * keys.len.i64() + answers[case]))

        # The number of a pair, which is the next where it is new.
        def pair_number(numbers: mutable NumberMap&, pair: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ =
                known: i64 = NumberMaps::found(numbers, pair, -1)
                return known if known >= 0
            NumberMaps::put(numbers, pair, numbers.used.i64())
            numbers.used.i64() - 1

        # What a feature and a set of companions are worth together.
        def worth(held: mutable CompanionAnswers&, keys: view[i64], labels: view[i64], chosen: view[i64]) -> i64 error[CompanionError] can[CompanionCaller, Memory.Allocate, Abort.Panic]:
            for companion in chosen |held, together: darray[i64] = keys.clone()| -> Decoders::right(together[:], labels, keys.len.i64(), keys.len.i64()):
                try observe(held, companion, keys.len)
                together <- joined(together[:], held.answers[held.rows[companion]:held.rows[companion] + keys.len.i64()])

        def before(left: WorthySet, right: WorthySet) -> bool:
            left.worth > right.worth or (left.worth == right.worth and left.number < right.number)

        # The numbers of the sets worth most, of equal ones the first.
        def best(worths: view[i64], wanted: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            order: mutable darray[WorthySet] = [WorthySet{number: number.i64(), worth: worth} for number, worth in worths.enumerate()]
            sort[WorthySet](order, before)
            [placed.number for place, placed in order.enumerate() if place.i64() < wanted]

        # The sets that are worth more than the feature alone.
        def worthy(held: mutable CompanionAnswers&, keys: view[i64], labels: view[i64], rule: CompanionRule&, alone: i64) -> WorthySets error[CompanionError] can[CompanionCaller, Memory.Allocate, Abort.Panic]:
            cases: i64 = keys.len.i64()
            for _ in 0..<rule.tried |held, found: WorthySets = WorthySets{sets: Rows::empty(), worths: []}, chosen: darray[i64] = [], perfect: i64 = 0| -> found:
                break if not Subsets::next(&chosen, rule.companions, rule.together)
                right: i64 = try worth(held, keys, labels, chosen[:])
                if right > alone:
                    Rows::add(&found.sets, chosen[:])
                    found.worths.push(right)
                    perfect <- perfect + (1 if right == cases else 0)
                    break if rule.early and perfect >= rule.wanted

        def fits(keys: view[i64], labels: view[i64], rule: CompanionRule&) -> bool can[Abort.Panic]:
            rule.companions >= 0 and rule.together > 0 and rule.tried > 0 and rule.wanted > 0 and Decoders::fits(keys, labels, keys.len.i64(), keys.len.i64())

    public:
        # The sets of companions with which a feature is worth more than alone, the best first and of equal ones those that were
        # tried first: smaller sets before larger, and those of a size in their order. `keys` has what the feature says of the
        # cases and `labels` what they are, by numbers below that of the cases.
        def refined(keys: view[i64], labels: view[i64], rule: CompanionRule&) -> NumberRows error[CompanionError] can[CompanionCaller, Memory.Allocate, Abort.Panic]:
            raise CompanionError.Malformed if not fits(keys, labels, rule)
            found: WorthySets =
                alone: i64 = Decoders::right(keys, labels, keys.len.i64(), keys.len.i64())
                return Rows::empty() if rule.early and alone == keys.len.i64()
                held: mutable CompanionAnswers = CompanionAnswers{rows: [-1 for _ in 0..<rule.companions], answers: []}
                _ = |held|
                    for companion in 0..<(0 if rule.early else rule.companions) |held|:
                        try observe(&held, companion, keys.len)
                try worthy(&held, keys, labels, rule, alone)
            for number in best(found.worths[:], rule.wanted) |sets: NumberRows = Rows::empty()| -> sets:
                Rows::add(&sets, Rows::row(&found.sets, number))
