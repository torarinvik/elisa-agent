"""
Relations composed from values and steps, of which those are taken that judgements pay for (THEORY §59).

The numbers composed are each value, the step between two values and, where they are deep, the step from a value to such a step.
A relation is whether two of them are the same. Its name costs the logarithm of how many relations have its size.
"""
include "./composing.elisa.inc"
include "./sameness.elisa.inc"

# A number composed of the values at some places of a situation: that at `held`, less those at `less` and `less_again` where
# these are not below 0.
struct ComposedNumber:
    probe: i64
    held: i64
    less: i64
    less_again: i64

# What was judged: for each situation the number at each slot, NaN for none, and whether it was good.
struct JudgedSituations:
    slots: view[i64]
    numbers: view[f64]
    good: view[u8]

# What a relation has to tell beyond what its name costs, how many are taken, and whether steps to steps are composed.
struct FindingRule:
    margin: f64
    most: i64
    deep: bool

module Finding:
    private:
        # The size of the largest number, and how many sums two sizes may have, with 0.
        const Largest: usize = 3
        const Sizes: usize = 7

        # How many values a number is made of.
        def size(number: ComposedNumber) -> i64:
            1 + (1 if number.less >= 0 else 0) + (1 if number.less_again >= 0 else 0)

        def number_of(situation: view[f64], number: ComposedNumber) -> f64 can[Abort.Panic]:
            step: f64 = situation[number.held] - situation[number.less] if number.less >= 0 else situation[number.held]
            step - situation[number.less_again] if number.less_again >= 0 else step

        def values(book: mutable ProbeBook&, slots: view[i64]) -> darray[ComposedNumber] can[Memory.Allocate, Abort.Panic]:
            for place, slot in slots.enumerate() |book, made: darray[ComposedNumber] = []| -> made:
                made.push(ComposedNumber{probe: Probes::value(book, slot), held: place.i64(), less: -1, less_again: -1})

        # The step from each value to each other.
        def steps(book: mutable ProbeBook&, held: view[ComposedNumber]) -> darray[ComposedNumber] can[Memory.Allocate, Abort.Panic]:
            for first in held |book, made: darray[ComposedNumber] = []| -> made:
                for second in held |book, made|:
                    if first.held != second.held:
                        made.push(ComposedNumber{probe: Probes::step(book, first.probe, second.probe), held: second.held, less: first.held, less_again: -1})

        # The step from each value to each step between others.
        def steps_to_steps(book: mutable ProbeBook&, slots: view[i64], held: view[ComposedNumber], between: view[ComposedNumber]) -> darray[ComposedNumber] can[Memory.Allocate, Abort.Panic]:
            for value in held |book, made: darray[ComposedNumber] = []| -> made:
                for step in between |book, made|:
                    if slots[value.held] != slots[step.held] and slots[value.held] != slots[step.less]:
                        made.push(ComposedNumber{probe: Probes::step(book, value.probe, step.probe), held: step.held, less: step.less, less_again: value.held})

        def composed(book: mutable ProbeBook&, slots: view[i64], deep: bool) -> darray[ComposedNumber] can[Memory.Allocate, Abort.Panic]:
            made: mutable darray[ComposedNumber] = values(book, slots)
            _ = |book, made|
                between: darray[ComposedNumber] = steps(book, made[:])
                further: darray[ComposedNumber] = steps_to_steps(book, slots, made[:], between[:]) if deep else []
                made.extend(between[:])
                made.extend(further[:])
            made

        # How many relations there are of each size, which is the sum of those of its two numbers.
        def named(sizes: view[i64]) -> f64[Sizes] can[Abort.Panic]:
            of_size: f64[Sizes] =
                for size in sizes |of_size: f64[Sizes] = []| -> of_size:
                    of_size[size] <- of_size[size] + 1.0
            for first in 1..<Largest + 1 |pairs: f64[Sizes] = []| -> pairs:
                for second in first..<Largest + 1 |pairs|:
                    count: f64 = of_size[first] * (of_size[first] - 1.0) / 2.0 if first == second else of_size[first] * of_size[second]
                    pairs[first + second] <- pairs[first + second] + count

        # What a relation costs by its size: the bits of its name among those of its size, of the judgements and the margin.
        def costs(sizes: view[i64], judged: usize, margin: f64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [log2(count if count > 1.0 else 1.0) + log2(judged.f64()) + margin for count in named(sizes)]

    public:
        # The relations that the judgements pay for, over some slots. The work grows with the square of the numbers
        # composed: where they are deep, with the sixth power of the slots.
        def relations(book: mutable ProbeBook&, judged: JudgedSituations, rule: FindingRule) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if rule.most < 0 or judged.numbers.len != judged.good.len * judged.slots.len
            return [] if judged.slots.len < 2 or judged.good.len == 0 or rule.most == 0
            made: darray[ComposedNumber] = composed(book, judged.slots, rule.deep)
            taken: mutable darray[i64] = [0 for _ in 0..<2 * rule.most]
            count: i64 = |taken|
                numbers: darray[f64] =
                    for situation in 0..<judged.good.len |numbers: darray[f64] = []| -> numbers:
                        for number in made |numbers|:
                            numbers.push(number_of(judged.numbers[situation * judged.slots.len:(situation + 1) * judged.slots.len], number))
                sizes: darray[i64] = [size(number) for number in made]
                asked: darray[f64] = costs(sizes[:], judged.good.len, rule.margin)
                SamenessSearch::search(numbers[:], made.count, judged.good, sizes[:], asked[:], taken[:])
            for pair in 0..<count |book, found: darray[i64] = []| -> found:
                found.push(Probes::same(book, made[taken[2 * pair]].probe, made[taken[2 * pair + 1]].probe))
