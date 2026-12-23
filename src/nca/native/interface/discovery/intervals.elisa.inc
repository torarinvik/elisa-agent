"""
The C interface of cutting a measured number into intervals by labels (THEORY §36.13, §36.14, `intervals/`).

`values` has what each case measures and `labels` its label, a number below `classes`. With `measuring` the caller is asked
what each case measures, and `values` gets the answers. The caller answers

    int64_t ask(uintptr_t context, int64_t question, int64_t row, const int64_t *below, const int64_t *above,
                size_t classes, double *numbers)

    0   What does the case `row` measure? `numbers[0]` gets it.
    1   How is a cut liked with so many cases of each label below and above it? `numbers[0]` gets it.
    2   Where does the boundary go between `numbers[0]` and `numbers[1]`? `numbers[0]` gets it: above the first and at most
        the second.

with 0, or less to end the call with status 202. Status 212 says that a measured number or a boundary is not finite, 213
that how a cut is liked is not, and 214 that a boundary is outside its gap.

`intervals_cut` finds the one cut that serves the most cases with the commonest label on either side. `intervals_fit` goes on
cutting where that serves the most cases more, into at most as many intervals as `rows` has room for. Among cuts that serve
as many stands the lowest with `ranking` 0, the purest with 1, and the one that the caller likes most with 2. `placing` puts
a boundary at the upper number of its gap with 0, in the middle with 1, and where the caller says with 2. `boundaries` gets
the boundaries in ascending order, `rows` for each interval a case with its commonest label, and `count` how many intervals
there are.
"""
include "../../intervals/fitting.elisa.inc"

struct ElisaAgentIntervalOptions layout(c):
    ranking: i64
    placing: i64
    measuring: u32

module IntervalInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Unmeasured: i32 = 212
        const Unranked: i32 = 213
        const Misplaced: i32 = 214

        def status(reason: IntervalError) -> i32:
            match reason:
                IntervalError.Malformed: Malformed
                IntervalError.Stopped: Stopped
                IntervalError.Unmeasured: Unmeasured
                IntervalError.Unranked: Unranked
                IntervalError.Misplaced: Misplaced

    public:
        # Asks the caller about no cut, with two numbers of which it changes the first.
        def asked(entry: void&, context: uintptr, question: i64, row: i64, numbers: mutable view[f64]) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            nothing: i64 = 0
            entry.call_as[fn(uintptr, i64, i64, i64&, i64&, usize, mutable f64&) -> i64](context, question, row, &nothing, &nothing, 0, &numbers[0]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        handler static CalledIntervals(entry: void&, context: uintptr) for IntervalCaller:
            def measure(row: i64, measured: mutable f64&) -> i64:
                numbers: mutable f64[2] = [0.0, 0.0]
                answer: i64 = asked(entry, context, 0, row, numbers[:])
                measured <- numbers[0]
                answer

            def rank(below: view[i64], above: view[i64], order: view[i64], liked: mutable f64&) -> i64:
                numbers: mutable f64[2] = [0.0, 0.0]
                answer: i64 = entry.call_as[fn(uintptr, i64, i64, i64&, i64&, usize, mutable f64&) -> i64](context, 1, -1, &below[0], &above[0], below.len, &numbers[0]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                liked <- numbers[0]
                answer

            def place(lower: f64, upper: f64, boundary: mutable f64&) -> i64:
                numbers: mutable f64[2] = [lower, upper]
                answer: i64 = asked(entry, context, 2, -1, numbers[:])
                boundary <- numbers[0]
                answer

    private:
        def fitted(values: mutable view[f64], labels: view[i64], classes: i64, options: ElisaAgentIntervalOptions&, whole: bool, ask: void&, context: uintptr, boundaries: mutable view[f64], rows: mutable view[i64]) -> i64 error[IntervalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            way: FittingWay = try Intervals::way(options.ranking, options.placing)
            can IntervalCaller with CalledIntervals(ask, context):
                if options.measuring != 0:
                    try Intervals::measure(values)
                return try Intervals::cut(values, labels, classes, way, boundaries, rows) if whole
                return try Intervals::refined(values, labels, classes, way, boundaries, rows)

        def answered(values: mutable view[f64], labels: view[i64], classes: i64, options: ElisaAgentIntervalOptions&, whole: bool, ask: uintptr, context: uintptr, boundaries: mutable view[f64], rows: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or count.len != 1
            catch fitted(values, labels, classes, options, whole, (ask.cast[void&] can Unsafe.PointerCast), context, boundaries, rows):
                intervals:
                    count[0] <- intervals
                    Success
                error reason: status(reason)

    public:
        def cut(values: mutable view[f64], labels: view[i64], classes: i64, options: ElisaAgentIntervalOptions&, ask: uintptr, context: uintptr, boundaries: mutable view[f64], rows: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            answered(values, labels, classes, options, true, ask, context, boundaries, rows, count)

        def fit(values: mutable view[f64], labels: view[i64], classes: i64, options: ElisaAgentIntervalOptions&, ask: uintptr, context: uintptr, boundaries: mutable view[f64], rows: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            answered(values, labels, classes, options, false, ask, context, boundaries, rows, count)

export fn elisa_agent_intervals_cut(values: mutable view[f64], labels: view[i64], classes: i64, options: ElisaAgentIntervalOptions&, ask: uintptr, context: uintptr, boundaries: mutable view[f64], rows: mutable view[i64], count: mutable view[i64]) -> i32 = IntervalInterface::cut
export fn elisa_agent_intervals_fit(values: mutable view[f64], labels: view[i64], classes: i64, options: ElisaAgentIntervalOptions&, ask: uintptr, context: uintptr, boundaries: mutable view[f64], rows: mutable view[i64], count: mutable view[i64]) -> i32 = IntervalInterface::fit
