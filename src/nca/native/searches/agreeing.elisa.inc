"""
The hypotheses of a caller that agree with all that was observed, what they answer together, and the input that tells
most of them apart.

A hypothesis may be a product of parts, each chosen from a family of its own; the parts of all families lie end to end,
and family f ends at `ends[f]`. One family is the plain case. Each part is judged by itself, so that the work is that of
all parts and not of all products.

There may be more products than an i64 counts. Their numbers are written in base 256, the lowest digit first.
"""

include "std:elisacore_bigint.elisa"

error AgreementError:
    # Counts do not fit together, or are not positive.
    Malformed
    # The caller could not go on.
    Stopped
    # No part of a family agrees with what was observed.
    Refuted
    # Parts of one family answer differently.
    Divided

effect AgreementCaller:
    # Whether a part answers a case as was observed, 1 or 0, or less to stop.
    def agrees(family: i64, part: i64, case: i64) -> i64

    # What a part answers on an input: equal answers have the same number until `begin`. Less than 0 to stop.
    def answer(family: i64, part: i64, input: i64) -> i64

    def begin() -> void

module Agreements:
    private:
        def start(ends: view[i64], family: usize) -> i64 can[Abort.Panic]:
            ends[family - 1] if family > 0 else 0

        # Whether each family has a part.
        def checked(ends: view[i64], cases: i64, evaluations: view[i64]) -> void error[AgreementError] can[Abort.Panic]:
            raise AgreementError.Malformed if cases < 0 or evaluations.len != 1
            raise AgreementError.Malformed if any family in 0..<ends.len where ends[family] <= start(ends, family)

        # The largest family whose products are counted: a remainder and one more digit stay within an i64.
        const LargestFamily: i64 = 0x7fffffffffffff

        def size(ends: view[i64], family: usize) -> i64 can[Abort.Panic]:
            ends[family] - start(ends, family)

        # Whether every family has a part, and none too many to count with.
        def countable(ends: view[i64]) -> bool can[Abort.Panic]:
            all family in 0..<ends.len where ends[family] > start(ends, family) and size(ends, family) <= LargestFamily

        # A number times a factor.
        def multiplied(digits: darray[u8], factor: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<digits.count + 8 |product: darray[u8] = [], carried: i64 = 0| -> product:
                break if place >= digits.count and carried == 0
                carried <- carried + (digits[place].i64() * factor if place < digits.count else 0)
                product.push((carried % 256).u8())
                carried <- carried / 256

        # A number divided by a factor, in its own place, and what remains.
        def divided(digits: mutable darray[u8]&, factor: i64) -> i64 can[Abort.Panic]:
            for back in 0..<digits.count |digits, left: i64 = 0| -> left:
                left <- left * 256 + digits[digits.count - 1 - back].i64()
                digits[digits.count - 1 - back] <- (left / factor).u8()
                left <- left % factor

        # Whether a part answers every case as was observed. Counts each answer before it is asked for.
        def agrees_with_all(family: i64, part: i64, cases: i64, evaluations: mutable view[i64]) -> bool error[AgreementError] can[AgreementCaller, Abort.Panic]:
            for case in 0..<cases |evaluations| -> true:
                evaluations[0] <- evaluations[0] + 1
                told: i64 = AgreementCaller.agrees(family, part, case)
                raise AgreementError.Stopped if told < 0
                return false if told == 0

        def answered(family: i64, part: i64, input: i64, evaluations: mutable view[i64]) -> i64 error[AgreementError] can[AgreementCaller, Abort.Panic]:
            evaluations[0] <- evaluations[0] + 1
            answer: i64 = AgreementCaller.answer(family, part, input)
            raise AgreementError.Stopped if answer < 0
            answer

        # How many parts of a family give the answer that most of them give on an input. `counts` is room for the answers.
        def most_alike(ends: view[i64], family: usize, input: i64, counts: mutable darray[i64]&, evaluations: mutable view[i64]) -> i64 error[AgreementError] can[AgreementCaller, Memory.Allocate, Abort.Panic]:
            AgreementCaller.begin()
            counts.resize(0)
            for part in start(ends, family)..<ends[family] |counts, evaluations, most: i64 = 0| -> most:
                answer: i64 = try answered(family.i64(), part, input, evaluations)
                while counts.count.i64() <= answer |counts|:
                    counts.push(0)
                counts[answer] <- counts[answer] + 1
                most <- counts[answer] if counts[answer] > most else most

    public:
        # How many products there are.
        def products(ends: view[i64]) -> darray[u8] error[AgreementError] can[Memory.Allocate, Abort.Panic]:
            raise AgreementError.Malformed if not countable(ends)
            (multiplied(count, size(ends, family)) for family in 0..<ends.len with count: darray[u8] = [1])

        # The part of each family in product `number`. The next number takes the next part of the last family.
        def product(ends: view[i64], number: view[u8]) -> darray[i64] error[AgreementError] can[Memory.Allocate, Abort.Panic]:
            raise AgreementError.Malformed if not countable(ends)
            parts, left =
                for back in 0..<ends.len |parts: darray[i64] = [0 for _ in ends], left: darray[u8] = number.clone()| -> (parts, left):
                    family: usize = ends.len - 1 - back
                    parts[family] <- start(ends, family) + divided(&left, size(ends, family))
            raise AgreementError.Malformed if any digit in left where digit != 0
            parts

        # The parts that answer every case as was observed, and where each family then ends among them. `evaluations` counts
        # the answers asked for.
        def fitted(ends: view[i64], cases: i64, kept_ends: mutable view[i64], evaluations: mutable view[i64]) -> darray[i64] error[AgreementError] can[AgreementCaller, Memory.Allocate, Abort.Panic]:
            try checked(ends, cases, evaluations)
            raise AgreementError.Malformed if kept_ends.len != ends.len
            for family in 0..<ends.len |evaluations, kept_ends, kept: darray[i64] = []| -> kept:
                for part in start(ends, family)..<ends[family] |evaluations, kept|:
                    kept.push(part) if try agrees_with_all(family.i64(), part, cases, evaluations)
                kept_ends[family] <- kept.count.i64()
                raise AgreementError.Refuted if kept_ends[family] == start(kept_ends, family)

        # Asks every part for its answer on an input, until two of a family differ. The first answer of each family is that
        # of the whole.
        def united(ends: view[i64], evaluations: mutable view[i64]) -> void error[AgreementError] can[AgreementCaller, Abort.Panic]:
            try checked(ends, 1, evaluations)
            for family in 0..<ends.len |evaluations|:
                AgreementCaller.begin()
                first: i64 = try answered(family.i64(), start(ends, family), 0, evaluations)
                for part in start(ends, family) + 1..<ends[family] |evaluations|:
                    raise AgreementError.Divided if (try answered(family.i64(), part, 0, evaluations)) != first

        # The first input whose commonest answer the fewest products of parts give, if fewer than all of them give it, or -1.
        def question(ends: view[i64], inputs: i64, evaluations: mutable view[i64]) -> i64 error[AgreementError] can[AgreementCaller, Memory.Allocate, Abort.Panic]:
            try checked(ends, inputs, evaluations)
            every: BigInt = (count * (ends[family] - start(ends, family)) for family in 0..<ends.len with count: BigInt = BigInt(1))
            for input in 0..<inputs |evaluations, counts: darray[i64] = [], best: i64 = -1, least: BigInt = every| -> best:
                largest: BigInt =
                    for family in 0..<ends.len |evaluations, counts, largest: BigInt = BigInt(1)| -> largest:
                        largest <- largest * (try most_alike(ends, family, input, &counts, evaluations))
                if largest < least:
                    best <- input
                    least <- largest
