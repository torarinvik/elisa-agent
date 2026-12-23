"""
The C interface of the search for a renaming that makes two structures the same (THEORY §58).

A structure is `marks`, one for each part, and `joins`, two parts to a join, which holds both ways. Marks are numbers
of the caller's, equal where the parts are marked alike.

`structures_describe` is given several structures end to end, each ending at its place in `ends` with its joins ending
at its place in `join_ends`, and numbers their parts, the same for two parts exactly when they are described alike.

`structures_rename` writes for each part of the first structure the part of the second it is paired with, and in
`found` 1, or 0 where no pairing keeps marks and joins.

`structures_may_match` is for structures read with doubts. A doubt has several ways, each a set of joins: all of them
lie end to end in `joins`, `ways` says where each way ends among them, and `doubts` where each doubt ends among the
ways. `found` receives 1 where some reading of the first is the same as some reading of the second. A structure with
more than `most` readings is taken as it was given.

`structures_read` writes the joins of reading `number` to `read`, each once with the lower part first, in order. The next
number takes the next way of the last doubt. `counts` receives how many readings there are and how many joins this one
has. With too little room in `read` it answers 7.
"""
include "../../learning/correspondence.elisa.inc"

module CorrespondenceInterface:
    private:
        const Success: i32 = 0
        const Small: i32 = 7
        const Shape: i32 = 20

        def answered(found: mutable view[i64], answer: bool) -> i32 can[Abort.Panic]:
            found[0] <- 1 if answer else 0
            Success

        def copied(numbers: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Shape if numbers.len != output.len
            for place, number in numbers.enumerate() |output|:
                output[place] <- number
            Success

        def paired(partners: darray[i64]?, output: mutable view[i64], found: mutable view[i64]) -> i32 can[Abort.Panic]:
            known: darray[i64] = get partners else return answered(found, false)
            _ = answered(found, true)
            copied(known[:], output)

    public:
        def describe(marks: view[i64], ends: view[i64], joins: view[i64], join_ends: view[i64], numbers: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            return Shape if numbers.len != marks.len
            catch Correspondence::described(marks, ends, joins, join_ends):
                told: copied(told[:], numbers)
                error _: Shape

        def rename(marks: view[i64], joins: view[i64], other_marks: view[i64], other_joins: view[i64], partners: mutable view[i64], found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            return Shape if found.len != 1 or partners.len != marks.len
            catch Correspondence::renaming(GivenStructure{marks: marks, joins: joins}, GivenStructure{marks: other_marks, joins: other_joins}):
                known: paired(known, partners, found)
                error _: Shape

        def may_match(marks: view[i64], joins: view[i64], doubted: view[i64], ways: view[i64], doubts: view[i64], other_marks: view[i64], other_joins: view[i64], other_doubted: view[i64], other_ways: view[i64], other_doubts: view[i64], most: i64, found: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            return Shape if found.len != 1
            catch Correspondence::may_be_alike(GivenStructure{marks: marks, joins: joins}, GivenStructure{marks: other_marks, joins: other_joins}, StructureDoubts{joins: doubted, ways: ways, doubts: doubts}, StructureDoubts{joins: other_doubted, ways: other_ways, doubts: other_doubts}, most):
                answer: answered(found, answer)
                error _: Shape

        def read(marks: view[i64], joins: view[i64], doubted: view[i64], ways: view[i64], doubts: view[i64], number: i64, read: mutable view[i64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            return Shape if counts.len != 2
            given: GivenStructure = GivenStructure{marks: marks, joins: joins}
            doubt: StructureDoubts = StructureDoubts{joins: doubted, ways: ways, doubts: doubts}
            counts[0] <-
                catch Correspondence::readings(&given, &doubt):
                    count: count
                    error _: return Shape
            catch Correspondence::reading(&given, &doubt, number):
                told:
                    counts[1] <- told.count.i64() / 2
                    return Small if told.count > read.len
                    copied(told[:], read[:told.count])
                error _: Shape

export fn elisa_agent_structures_read(marks: view[i64], joins: view[i64], doubted: view[i64], ways: view[i64], doubts: view[i64], number: i64, read: mutable view[i64], counts: mutable view[i64]) -> i32 = CorrespondenceInterface::read
export fn elisa_agent_structures_describe(marks: view[i64], ends: view[i64], joins: view[i64], join_ends: view[i64], numbers: mutable view[i64]) -> i32 = CorrespondenceInterface::describe
export fn elisa_agent_structures_rename(marks: view[i64], joins: view[i64], other_marks: view[i64], other_joins: view[i64], partners: mutable view[i64], found: mutable view[i64]) -> i32 = CorrespondenceInterface::rename
export fn elisa_agent_structures_may_match(marks: view[i64], joins: view[i64], doubted: view[i64], ways: view[i64], doubts: view[i64], other_marks: view[i64], other_joins: view[i64], other_doubted: view[i64], other_ways: view[i64], other_doubts: view[i64], most: i64, found: mutable view[i64]) -> i32 = CorrespondenceInterface::may_match
