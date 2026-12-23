"""
Cutting a measured number into intervals by the labels of the cases (THEORY §36.13, §36.14).

The caller has the cases, and may say what a case measures, how it likes one of several cuts that serve as many cases, and
where in the gap between two measured numbers a boundary is to be. The searching for the best cut of one interval is Elisa
Learn's where the caller does not rank cuts.
"""
include "std:collections.elisa"
include "estimation/partitions.elisa"

error IntervalError:
    # Numbers do not fit together, or a limit is not positive.
    Malformed
    # The caller could not go on.
    Stopped
    # What a case measures or where a boundary is put is no finite number.
    Unmeasured
    # How the caller likes a cut is no finite number.
    Unranked
    # A boundary is not above the lower number and at most the upper one.
    Misplaced

# Which of the cuts that serve as many cases stands: the lowest, the purest, or the one that the caller likes most.
const enum CutRanking of i64:
    Lowest = 0
    Purest = 1
    Asked = 2

# Where a boundary is put: at the upper number of its gap, in the middle, or where the caller says.
const enum BoundaryPlacing of i64:
    Upper = 0
    Middle = 1
    Asked = 2

# Each answers 0, 1 where it has no finite number to give, or less to stop.
effect IntervalCaller:
    def measure(row: i64, measured: mutable f64&) -> i64

    # How a cut is liked with so many cases of each label below and above it. `order` has the labels in the order in which
    # they come first in the interval.
    def rank(below: view[i64], above: view[i64], order: view[i64], liked: mutable f64&) -> i64

    def place(lower: f64, upper: f64, boundary: mutable f64&) -> i64

struct FittingWay:
    ranking: CutRanking
    placing: BoundaryPlacing

# A case at its place among the ordered ones.
struct MeasuredCase:
    value: f64
    row: i64

struct OrderedCases:
    values: darray[f64]
    labels: darray[i64]
    rows: darray[i64]
    classes: i64

# An interval of the ordered cases, where it is best cut and how many more cases that serves: none where this is -1.
struct CutInterval:
    start: i64
    stop: i64
    middle: i64
    gain: i64

module Intervals:
    private:
        # The gain of an interval whose best cut was not looked for.
        const Unknown: i64 = -2

        def finite(number: f64) -> bool:
            number - number == 0.0

        def told(answer: i64, number: f64, otherwise: IntervalError) -> f64 error[IntervalError]:
            raise IntervalError.Stopped if answer < 0
            raise otherwise if answer > 0 or not finite(number)
            number

        def before(left: MeasuredCase, right: MeasuredCase) -> bool:
            left.value < right.value or (left.value == right.value and left.row < right.row)

        # The cases by what they measure, those that measure the same in their own order.
        def ordered(values: view[f64], labels: view[i64], classes: i64) -> OrderedCases error[IntervalError] can[Memory.Allocate, Abort.Panic]:
            raise IntervalError.Malformed if values.len != labels.len or values.len == 0 or values.len > Partitions::MaxObservations
            raise IntervalError.Malformed if any label in labels where label < 0 or label >= classes
            raise IntervalError.Unmeasured if any value in values where not finite(value)
            cases: mutable darray[MeasuredCase] = [MeasuredCase{value: value, row: row.i64()} for row, value in values.enumerate()]
            sort[MeasuredCase](cases, before)
            OrderedCases{values: [case.value for case in cases], labels: [labels[case.row] for case in cases], rows: [case.row for case in cases], classes: classes}

        def counted(labels: view[i64], classes: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for label in labels |counts: darray[i64] = [0 for _ in 0..<classes]| -> counts:
                counts[label] <- counts[label] + 1

        # The labels in the order in which they come first.
        def met(labels: view[i64], classes: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for label in labels |order: darray[i64] = [], seen: darray[bool] = [false for _ in 0..<classes]| -> order:
                order.push(label) if not seen[label]
                seen[label] <- true

        # The commonest label, the one that comes first in `order` among equals.
        def commonest(counts: view[i64], order: view[i64]) -> i64 can[Abort.Panic]:
            for label in order |best: i64 = order[0]| -> best:
                best <- label if counts[label] > counts[best] else best

        # How the caller likes a cut.
        def liked(below: view[i64], above: view[i64], order: view[i64]) -> f64 error[IntervalError] can[IntervalCaller, Abort.Panic]:
            number: mutable f64 = 0.0
            answer: i64 = IntervalCaller.rank(below, above, order, &number)
            try told(answer, number, IntervalError.Unranked)

        # The best cut of ordered cases where the caller ranks those that serve as many.
        def asked_cut(values: view[f64], labels: view[i64], classes: i64) -> Partitions::Split error[IntervalError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            order: darray[i64] = met(labels, classes)
            nothing: Partitions::Split = Partitions::Split{position: 0, lower: -1, upper: -1, score: -1}
            for position in 1..<values.len |below: darray[i64] = [0 for _ in 0..<classes], above: darray[i64] = counted(labels, classes), most: f64 = 0.0, best: Partitions::Split = nothing| -> best:
                below[labels[position - 1]] <- below[labels[position - 1]] + 1
                above[labels[position - 1]] <- above[labels[position - 1]] - 1
                continue if values[position - 1] == values[position]
                best, most <-
                    lower: i64 = commonest(below[:], order[:])
                    upper: i64 = commonest(above[:], order[:])
                    score: i64 = below[lower] + above[upper]
                    ranked: f64 = try liked(below[:], above[:], order[:])
                    if score > best.score or (score == best.score and ranked > most):
                        (Partitions::Split{position: position.i64(), lower: lower, upper: upper, score: score}, ranked)
                    else:
                        (best, most)

        def best_cut(cases: OrderedCases&, start: i64, stop: i64, ranking: CutRanking) -> Partitions::Split error[IntervalError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            return try asked_cut(cases.values[start:stop], cases.labels[start:stop], cases.classes) if ranking == CutRanking.Asked
            Partitions::best_split(cases.values[start:stop], cases.labels[start:stop], cases.classes.usize(), ranking == CutRanking.Purest)

        # The commonest label inside an interval.
        def inside(cases: OrderedCases&, start: i64, stop: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            commonest(counted(cases.labels[start:stop], cases.classes)[:], met(cases.labels[start:stop], cases.classes)[:])

        # An interval with its best cut. One whose cases all have one label is not cut.
        def judged(cases: OrderedCases&, start: i64, stop: i64, ranking: CutRanking) -> CutInterval error[IntervalError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            served: i64 =
                counts: darray[i64] = counted(cases.labels[start:stop], cases.classes)
                counts[commonest(counts[:], met(cases.labels[start:stop], cases.classes)[:])]
            return CutInterval{start: start, stop: stop, middle: start, gain: -1} if served == stop - start
            cut: Partitions::Split = try best_cut(cases, start, stop, ranking)
            CutInterval{start: start, stop: stop, middle: start + cut.position, gain: cut.score - served if cut.position > 0 else -1}

        # The interval whose cut serves the most cases more, the first of equals, or -1.
        def chosen(intervals: view[CutInterval]) -> i64 can[Abort.Panic]:
            for place, interval in intervals.enumerate() |best: i64 = -1, gain: i64 = -1| -> best:
                if interval.gain > gain:
                    best <- place.i64()
                    gain <- interval.gain

        # Cuts the interval at a place, whose halves then stand there.
        def halve(intervals: mutable darray[CutInterval]&, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            whole: CutInterval = intervals[place]
            intervals.push(whole)
            for back in 0..<intervals.count.i64() - 2 - place |intervals|:
                intervals[intervals.count.i64() - 1 - back] <- intervals[intervals.count.i64() - 2 - back]
            intervals[place] <- CutInterval{start: whole.start, stop: whole.middle, middle: 0, gain: Unknown}
            intervals[place + 1] <- CutInterval{start: whole.middle, stop: whole.stop, middle: 0, gain: Unknown}

        # Cuts ordered cases into at most `most` intervals, each time where it serves the most cases more.
        def divided(cases: OrderedCases&, most: usize, ranking: CutRanking) -> darray[CutInterval] error[IntervalError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            while intervals.count < most |intervals: darray[CutInterval] = [CutInterval{start: 0, stop: cases.rows.count.i64(), middle: 0, gain: Unknown}]| -> intervals:
                for place in 0..<intervals.count |intervals|:
                    continue if intervals[place].gain != Unknown
                    intervals[place] <- try judged(cases, intervals[place].start, intervals[place].stop, ranking)
                place: i64 = chosen(intervals[:])
                break if place < 0
                halve(&intervals, place)

        # Where the boundary before the ordered case at `position` is put.
        def placed(cases: OrderedCases&, position: i64, placing: BoundaryPlacing) -> f64 error[IntervalError] can[IntervalCaller, Abort.Panic]:
            match placing:
                BoundaryPlacing.Upper: cases.values[position]
                BoundaryPlacing.Middle: middle(cases.values[position - 1], cases.values[position])
                BoundaryPlacing.Asked: try asked_place(cases.values[position - 1], cases.values[position])

        def asked_place(lower: f64, upper: f64) -> f64 error[IntervalError] can[IntervalCaller, Abort.Panic]:
            number: f64 =
                boundary: mutable f64 = 0.0
                answer: i64 = IntervalCaller.place(lower, upper, &boundary)
                try told(answer, boundary, IntervalError.Unmeasured)
            raise IntervalError.Misplaced if not (lower < number and number <= upper)
            number

        # The first of the ordered cases with a label.
        def first_row(cases: OrderedCases&, label: i64) -> i64 can[Abort.Panic]:
            for place, held in cases.labels.enumerate():
                return cases.rows[place] if held == label
            -1

        def purity(counts: view[i64]) -> f64 error[IntervalError] can[Abort.Panic]:
            total: i64 = (sum + count for count in counts with sum: i64 = 0)
            raise IntervalError.Malformed if total <= 0
            (sum + count * count for count in counts with sum: i64 = 0).f64() / total.f64()

    public:
        # A way of fitting from the numbers of its ranking and placing.
        def way(ranking: i64, placing: i64) -> FittingWay error[IntervalError]:
            raise IntervalError.Malformed if ranking < 0 or ranking > 2 or placing < 0 or placing > 2
            FittingWay{
                ranking: CutRanking.Lowest if ranking == 0 else CutRanking.Purest if ranking == 1 else CutRanking.Asked,
                placing: BoundaryPlacing.Upper if placing == 0 else BoundaryPlacing.Middle if placing == 1 else BoundaryPlacing.Asked
            }

        # The middle of a gap, or its upper number where rounding leaves nothing between.
        def middle(lower: f64, upper: f64) -> f64:
            between: f64 = lower / 2.0 + upper / 2.0
            between if lower < between and between <= upper else upper

        # How pure a cut leaves the two sides, with so many cases of each label.
        def cut_purity(below: view[i64], above: view[i64]) -> f64 error[IntervalError] can[Abort.Panic]:
            lower: f64 = try purity(below)
            upper: f64 = try purity(above)
            lower + upper

        # How many boundaries are at or below a number. They are in ascending order.
        def interval_of(boundaries: view[f64], number: f64) -> i64 can[Abort.Panic]:
            while low < high |low: usize = 0, high: usize = boundaries.len| -> low.i64():
                centre: usize = (low + high) / 2
                if number < boundaries[centre]:
                    high <- centre
                else:
                    low <- centre + 1

        # Asks what each case measures.
        def measure(values: mutable view[f64]) -> void error[IntervalError] can[IntervalCaller, Abort.Panic]:
            for row in 0..<values.len |values|:
                number: mutable f64 = 0.0
                answer: i64 = IntervalCaller.measure(row.i64(), &number)
                values[row] <- try told(answer, number, IntervalError.Unmeasured)

        # Finds the one cut that serves the most cases, also where all have one label. Writes its boundary and a case with
        # the commonest label below and above it, and gives 2, or 1 where nothing can be cut.
        def cut(values: view[f64], labels: view[i64], classes: i64, way: FittingWay, boundaries: mutable view[f64], rows: mutable view[i64]) -> i64 error[IntervalError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            raise IntervalError.Malformed if boundaries.len < 1 or rows.len < 2
            cases: OrderedCases = try ordered(values, labels, classes)
            _ = |boundaries, rows|
                best: Partitions::Split = try best_cut(&cases, 0, cases.rows.count.i64(), way.ranking)
                return 1 if best.position == 0
                boundaries[0] <- try placed(&cases, best.position, way.placing)
                rows[0] <- first_row(&cases, best.lower)
                rows[1] <- first_row(&cases, best.upper)
            2

        # Cuts into at most as many intervals as `rows` has room for. Writes the boundaries and for each interval a case
        # with its commonest label, and gives how many intervals there are.
        def refined(values: view[f64], labels: view[i64], classes: i64, way: FittingWay, boundaries: mutable view[f64], rows: mutable view[i64]) -> i64 error[IntervalError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            raise IntervalError.Malformed if rows.len < 1 or boundaries.len + 1 < rows.len
            cases: OrderedCases = try ordered(values, labels, classes)
            intervals: darray[CutInterval] = try divided(&cases, rows.len, way.ranking)
            for place in 1..<intervals.count |boundaries|:
                boundaries[place - 1] <- try placed(&cases, intervals[place].start, way.placing)
            for place, interval in intervals.enumerate() |rows| -> intervals.count.i64():
                rows[place] <- first_row(&cases, inside(&cases, interval.start, interval.stop))
