"""
The C interface of growing prototypes until they tell categories apart (THEORY §36.52 to §36.54, `prototypes/growing.elisa.inc`).

Case c is a row of `width` numbers in `values` with the category `labels[c]`, and categories are numbered from 0 to below
`categories`, each with a case. Every category begins with an allowance of one prototype. A candidate says of each case the
category that most cases nearest to the same prototype have; growing ends when at most `wrong` cases are said wrongly, or
when a category would have more than `of_category` prototypes or all together more than `of_all`. Each time every allowance
grows by one, with `by_wrong` only that of the category with the most cases said wrongly, and with `trials` at most so many
candidates are tried in a search over allowances.

`prototypes_read` gives for each candidate the allowances of the categories and where its prototypes, `width` numbers each,
end in `prototypes`. `sizes` gets how many numbers there are for the three; status 87 says that they do not fit.
"""
include "../handles.elisa.inc"
include "../../prototypes/growing.elisa.inc"

struct ElisaAgentGrowthLimits layout(c):
    of_category: i64
    of_all: i64
    wrong: i64
    steps: i64
    trials: i64
    by_wrong: u32

module PrototypeInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Numeric: i32 = 219

        def write[T](numbers: view[T], output: mutable view[T]) -> void can[Abort.Panic]:
            for place, number in numbers.enumerate() |output|:
                output[place] <- number

        def told(growth: PrototypeGrowth&, allowances: mutable view[i64], ends: mutable view[i64], prototypes: mutable view[f64], sizes: mutable view[i64]) -> i32 can[Abort.Panic]:
            sizes[0] <- growth.allowances.values.count.i64()
            sizes[1] <- growth.ends.count.i64()
            sizes[2] <- growth.prototypes.count.i64()
            return Small if allowances.len < growth.allowances.values.count or ends.len < growth.ends.count or prototypes.len < growth.prototypes.count
            write[i64](growth.allowances.values[:], allowances)
            write[i64](growth.ends[:], ends)
            write[f64](growth.prototypes[:], prototypes)
            Success

    public:
        def grow(values: view[f64], width: usize, labels: view[i64], categories: i64, limits: ElisaAgentGrowthLimits&, growth: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if growth.len != 1
            wanted: GrowthLimits = GrowthLimits{of_category: limits.of_category, of_all: limits.of_all, wrong: limits.wrong, steps: limits.steps, by_wrong: limits.by_wrong != 0, trials: limits.trials}
            catch PrototypeGrowing::grown(values, width, labels, categories, &wanted):
                made: Handles::settled[PrototypeGrowth](move made, growth)
                error reason: Malformed if reason == GrowthError.Malformed else Numeric

        def read(growth: uintptr, allowances: mutable view[i64], ends: mutable view[i64], prototypes: mutable view[f64], sizes: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if growth == 0 or sizes.len != 3
            told(Handles::at[PrototypeGrowth](growth), allowances, ends, prototypes, sizes)

        def close(growth: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[PrototypeGrowth](growth)

export fn elisa_agent_prototypes_grow(values: view[f64], width: usize, labels: view[i64], categories: i64, limits: ElisaAgentGrowthLimits&, growth: mutable view[uintptr]) -> i32 = PrototypeInterface::grow
export fn elisa_agent_prototypes_read(growth: uintptr, allowances: mutable view[i64], ends: mutable view[i64], prototypes: mutable view[f64], sizes: mutable view[i64]) -> i32 = PrototypeInterface::read
export fn elisa_agent_prototypes_close(growth: uintptr) -> void = PrototypeInterface::close
