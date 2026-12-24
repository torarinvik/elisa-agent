"""Tables that the saved forms of several learners have in common: real numbers, truths and rows of numbers."""
include "./learner_bytes.elisa.inc"
include "../planner/rows.elisa.inc"

module LearnerRows:
    public:
        def with_reals(output: mutable darray[u8], values: view[f64]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            bits: darray[i64] = [learner_number_bits(value).i64() for value in values]
            LearnerBytes::with_numbers(output, bits[:])

        def with_truths(output: mutable darray[u8], values: view[bool]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            flags: darray[u8] = [LearnerBytes::flag(value).u8() for value in values]
            LearnerBytes::with_flags(output, flags[:])

        def with_rows(output: mutable darray[u8], rows: NumberRows&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            LearnerBytes::with_numbers(LearnerBytes::with_numbers(output, rows.values[:]), rows.ends[:])

        # What follows fills tables where they are, so that they stay in the region of the learner that they belong to.
        def fill_numbers(table: mutable darray[i64]&, image: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            table.resize(0)
            table.extend((try LearnerBytes::numbers_at(image, place))[:])

        def fill_reals(table: mutable darray[f64]&, image: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            table.resize(0)
            for bits in try LearnerBytes::numbers_at(image, place) |table|:
                table.push(learner_number(bits.u64()))

        def fill_truths(table: mutable darray[bool]&, image: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            table.resize(0)
            for flag in try LearnerBytes::flags_at(image, place) |table|:
                raise SavedLearnerError.Damaged if flag > 1
                table.push(flag == 1)

        # Rows whose ends rise to the count of their values.
        def fill_rows(rows: mutable NumberRows&, image: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            try fill_numbers(&rows.values, image, place)
            try fill_numbers(&rows.ends, image, place)
            raise SavedLearnerError.Damaged if not rising(rows.ends[:], rows.values.count.i64())

        # Whether each of some ends lies no earlier than the one before it, and the last at `whole`.
        def rising(ends: view[i64], whole: i64) -> bool can[Abort.Panic]:
            last: i64 = ends[ends.len - 1] if ends.len > 0 else 0
            last == whole and (all row in 0..<ends.len where ends[row] >= (ends[row - 1] if row > 0 else 0))
