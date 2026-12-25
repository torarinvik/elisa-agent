"""
Learning which cases an expert fails on from what they measure, and proposing experts for these (THEORY §36.27 to §36.39).

The caller says of each case whether the expert in use fails on it and which signal that gives. Each measurement is cut into
intervals by the signals, which makes a router, and the intervals of the best routers are regions that get experts of their
own.
"""
include "./proposing.elisa.inc"
include "../intervals/fitting.elisa.inc"

error RoutingError:
    # What the proposing of experts refuses.
    Malformed
    Stopped
    Foreign
    Costly
    # What the cutting into intervals refuses.
    Unmeasured
    Unranked
    Misplaced
    # A learned measurement takes something else than the expert in use.
    Unfitting

# An answer below 0 stops.
effect RoutingCaller:
    # The number of the signal of a case, below the number of cases, and whether the expert in use fails on it.
    def signal(row: i64, fails: mutable bool&) -> i64

    # Has no more than so many measurements learned, and says how many there are in all.
    def learn(most: i64) -> i64

    # Whether a learned measurement fits, 1 or 0.
    def fits(measurement: i64) -> i64

    # What a measurement says of a case: 0, or 1 for no finite number.
    def measured(measurement: i64, row: i64, value: mutable f64&) -> i64

struct RoutingLimits:
    # How many measurements are tried, and how many routers get experts.
    measurements: i64
    routers: i64
    # Whether the routers whose intervals tell the signals best come first.
    screening: bool
    # Into how many intervals a measurement is cut. Into two it is cut once, also where all signals are one.
    intervals: i64
    way: FittingWay
    regions: RegionLimits

struct Router:
    measurement: i64
    # On how many cases the commonest signal of their interval is theirs.
    score: i64
    # Where its boundaries end.
    last: i64
    first: i64

# The routers used, their boundaries, and where the offers of each end.
struct RoutedOffers:
    routers: mutable darray[Router]
    boundaries: mutable darray[f64]
    ends: mutable darray[i64]
    offered: mutable RegionOffers

module RegionRouting:
    private:
        def told(answer: i64) -> i64 error[RoutingError]:
            raise RoutingError.Stopped if answer < 0
            answer

        def of_regions(reason: RegionError) -> RoutingError:
            match reason:
                RegionError.Malformed: RoutingError.Malformed
                RegionError.Stopped: RoutingError.Stopped
                RegionError.Foreign: RoutingError.Foreign
                RegionError.Costly: RoutingError.Costly

        def of_intervals(reason: IntervalError) -> RoutingError:
            match reason:
                IntervalError.Malformed: RoutingError.Malformed
                IntervalError.Stopped: RoutingError.Stopped
                IntervalError.Unmeasured: RoutingError.Unmeasured
                IntervalError.Unranked: RoutingError.Unranked
                IntervalError.Misplaced: RoutingError.Misplaced

        # Asks for the signal of each case. False where the expert in use never fails or all signals are one.
        def signalled(signals: mutable view[i64], wrong: mutable view[bool]) -> bool error[RoutingError] can[RoutingCaller, Abort.Panic]:
            for row in 0..<signals.len |signals, wrong, some: bool = false, several: bool = false| -> (some and several):
                signals[row] <-
                    fails: mutable bool = false
                    number: i64 = try told(RoutingCaller.signal(row.i64(), &fails))
                    wrong[row] <- fails
                    number
                raise RoutingError.Malformed if signals[row] >= signals.len.i64()
                some <- some or wrong[row]
                several <- several or signals[row] != signals[0]

        # How many measurements there are to try. `given` are there already.
        def available(given: i64, most: i64) -> i64 error[RoutingError] can[RoutingCaller, Abort.Panic]:
            return given if given >= most
            count: i64 = try told(RoutingCaller.learn(most - given))
            raise RoutingError.Malformed if count < given or count > most
            for measurement in given..<count:
                fits: i64 = try told(RoutingCaller.fits(measurement))
                raise RoutingError.Unfitting if fits == 0
            count

        def number(measurement: i64, row: i64) -> f64 error[RoutingError] can[RoutingCaller, Abort.Panic]:
            value: mutable f64 = 0.0
            _ = |value|
                answer: i64 = try told(RoutingCaller.measured(measurement, row, &value))
                raise RoutingError.Unmeasured if answer > 0
            raise RoutingError.Unmeasured if not (value - value == 0.0)
            value

        def measure(measurement: i64, values: mutable view[f64]) -> void error[RoutingError] can[RoutingCaller, Abort.Panic]:
            for row in 0..<values.len |values|:
                values[row] <- try number(measurement, row.i64())

        def cut(values: view[f64], signals: view[i64], limits: RoutingLimits&, boundaries: mutable view[f64], rows: mutable view[i64]) -> i64 error[IntervalError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            return try Intervals::cut(values, signals, signals.len.i64(), limits.way, boundaries, rows) if limits.intervals == 2
            try Intervals::refined(values, signals, signals.len.i64(), limits.way, boundaries, rows)

        # Cuts a measurement into intervals by the signals and adds their boundaries. False where it cannot be cut.
        def fitted(state: mutable RoutedOffers&, values: view[f64], signals: view[i64], limits: RoutingLimits&) -> bool error[RoutingError] can[IntervalCaller, Memory.Allocate, Abort.Panic]:
            rows: mutable darray[i64] = [0 for _ in 0..<(limits.intervals if limits.intervals < values.len.i64() else values.len.i64())]
            boundaries: mutable darray[f64] = [0.0 for _ in rows]
            catch cut(values, signals, limits, boundaries[:], rows[:]):
                count:
                    state.boundaries.extend(boundaries[0:count - 1])
                    count > 1 or limits.intervals != 2
                error reason: raise of_intervals(reason)

        def intervals_of(boundaries: view[f64], values: view[f64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [Intervals::interval_of(boundaries, value) for value in values]

        # How many cases of an interval have its commonest signal.
        def commonest(intervals: view[i64], signals: view[i64], interval: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            for row in 0..<signals.len |counts: darray[i64] = [0 for _ in signals], most: i64 = 0| -> most:
                continue if intervals[row] != interval
                counts[signals[row]] <- counts[signals[row]] + 1
                most <- counts[signals[row]] if counts[signals[row]] > most else most

        # On how many cases the commonest signal of their interval is theirs.
        def score(intervals: view[i64], count: i64, signals: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            (total + commonest(intervals, signals, interval) for interval in 0..<count with total: i64 = 0)

        def tells_better(left: Router, right: Router) -> bool:
            left.score > right.score or (left.score == right.score and left.measurement < right.measurement)

        def make_router(state: mutable RoutedOffers&, measurement: i64, signals: view[i64], limits: RoutingLimits&, values: mutable view[f64]) -> void error[RoutingError] can[RoutingCaller, IntervalCaller, Memory.Allocate, Abort.Panic]:
            first: i64 = state.boundaries.count.i64()
            try measure(measurement, values)
            if try fitted(state, values, signals, limits):
                told_signals: i64 = score(intervals_of(state.boundaries[first:], values)[:], state.boundaries.count.i64() - first + 1, signals) if limits.screening else 0
                state.routers.push(Router{measurement: measurement, score: told_signals, first: first, last: state.boundaries.count.i64()})

        # Makes a router of each measurement that can be cut. `values` gets what they measure, one row for each.
        def make_routers(state: mutable RoutedOffers&, measurements: i64, signals: view[i64], limits: RoutingLimits&, values: mutable darray[f64]&) -> void error[RoutingError] can[RoutingCaller, IntervalCaller, Memory.Allocate, Abort.Panic]:
            for measurement in 0..<measurements |state, values|:
                values.resize(((measurement + 1) * signals.len.i64()).usize())
                try make_router(state, measurement, signals, limits, values[measurement.usize() * signals.len:])
            if limits.screening:
                sort[Router](state.routers, tells_better)

        # Has experts proposed for the intervals of a router.
        def serve(state: mutable RoutedOffers&, router: Router, values: view[f64], wrong: view[bool], limits: RoutingLimits&) -> void error[RoutingError] can[RegionCaller, Memory.Allocate, Abort.Panic]:
            intervals: darray[i64] = intervals_of(state.boundaries[router.first:router.last], values)
            catch RegionProposals::serve(&state.offered, intervals[:], wrong, &limits.regions):
                _: state.ends.push(state.offered.offers.ends.count.i64())
                error reason: raise of_regions(reason)

        def route(state: mutable RoutedOffers&, cases: i64, given: i64, limits: RoutingLimits&) -> void error[RoutingError] can[RoutingCaller, IntervalCaller, RegionCaller, Memory.Allocate, Abort.Panic]:
            signals: mutable darray[i64] = [0 for _ in 0..<cases]
            wrong: mutable darray[bool] = [false for _ in 0..<cases]
            return if not (try signalled(signals[:], wrong[:]))
            values: mutable darray[f64] = []
            _ = |state, values|
                measurements: i64 = try available(given, limits.measurements)
                try make_routers(state, measurements, signals[:], limits, &values)
            for place in 0..<state.routers.count |state|:
                break if place.i64() == limits.routers
                row: usize = state.routers[place].measurement.usize() * signals.count
                try serve(state, state.routers[place], values[row:row + signals.count], wrong[:], limits)

        def routed(state: mutable RoutedOffers, cases: i64, given: i64, limits: RoutingLimits&) -> RoutedOffers error[RoutingError] can[RoutingCaller, IntervalCaller, RegionCaller, Memory.Allocate, Abort.Panic]:
            _ = |state|
                try route(&state, cases, given, limits)
            state

    public:
        # The offers for so many cases with `given` measurements and those that may be learned.
        def offered(cases: i64, given: i64, limits: RoutingLimits&) -> RoutedOffers error[RoutingError] can[RoutingCaller, IntervalCaller, RegionCaller, Memory.Allocate, Abort.Panic]:
            raise RoutingError.Malformed if cases < 2 or given < 0 or given > limits.measurements or limits.routers < 1 or limits.intervals < 1 or not RegionProposals::sensible(&limits.regions)
            nothing: RoutedOffers = RoutedOffers{routers: [], boundaries: [], ends: [], offered: RegionProposals::nothing()}
            try routed(nothing, cases, given, limits)
