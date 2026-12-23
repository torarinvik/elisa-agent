"""
The C interface of proposing experts for the regions of an expert's errors (THEORY §36.26, §36.31 to §36.33, `regions/`).

`regions_propose` asks the caller for the region of each of `cases` cases, numbered from 0, and has experts proposed for the
`regions` with the most errors. Up to `refinements` times it has the best expert of a region refined that is still wrong
there. Then it puts together up to `combinations` choices of experts for several regions, those first that are right on the
most cases and then those that cost least. Expert 0 is the one in use, and those proposed are numbered as they come. The
caller answers

    int64_t ask(uintptr_t context, int64_t question, int64_t expert, const int64_t *rows, size_t count, double *cost)

    0   In which region is the case `rows[0]`? A number below that of the cases.
    1   Is the expert right on the case `rows[0]`? 1 or 0.
    2   Propose experts for these cases. How many were proposed in all?
    3   Propose experts that go on from `expert` for these cases. How many were proposed in all?
    4   What does the expert cost? `cost[0]` gets it. 1, or 0 if it is the one in use itself, or 2 if it cannot stand in for
        that, which ends the call with status 215.

An answer below 0 ends the call with status 202, and a cost that is not finite and nonnegative with status 216.

`regions_route` learns the regions too. The caller says of each case which signal it gives, and each measurement is cut into
`intervals` intervals by the signals, which makes a router. The first `routers` routers get experts for their intervals,
those first that tell the signals best where `screening` is not 0. `given` measurements are there, and up to `measurements`
are tried. Nothing is offered where the expert in use never fails or all signals are one. `ranking` and `placing` are those
of `intervals_fit`, whose `ask` with the questions 1 and 2 is `rank` here. `ask` answers more questions:

    5   Which signal does the case `rows[0]` give? A number below that of the cases. `cost[0]` gets 1 if the expert in use
        fails on it and 0 if not.
    6   Have up to `expert` measurements learned. How many measurements are there in all?
    7   Does the learned measurement `expert` take what the expert in use does? 1, or 0, which gives status 217.
    8   What does the measurement `expert` say of the case `rows[0]`? `cost[0]` gets it.

`regions_routers` gives three numbers for each router used: its measurement, where its boundaries end in `boundaries` and
where its offers end. `sizes` gets how many numbers there are for `routers` and `boundaries`.

`regions_offers` gives the offers, each as pairs of a region and an expert: `ends` says where each ends in `pairs`. `seeds`
says for every expert which one it goes on from, or 0. `sizes` gets how many numbers there are for `pairs`, `ends` and
`seeds`; status 87 says that they do not fit.
"""
include "../handles.elisa.inc"
include "./intervals.elisa.inc"
include "../../regions/routing.elisa.inc"

struct ElisaAgentRegionLimits layout(c):
    regions: i64
    combinations: i64
    refinements: i64

struct ElisaAgentRoutingLimits layout(c):
    measurements: i64
    routers: i64
    intervals: i64
    ranking: i64
    placing: i64
    screening: u32
    regions: ElisaAgentRegionLimits

# The offers that a host holds, the expert that each one goes on from, and the routers with their boundaries.
struct HeldOffers:
    memory: owned region
    pairs: darray[i64] @memory
    ends: darray[i64] @memory
    seeds: darray[i64] @memory
    routers: darray[i64] @memory
    boundaries: darray[f64] @memory

module RegionInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Foreign: i32 = 215
        const Costly: i32 = 216
        const Unmeasured: i32 = 212
        const Unranked: i32 = 213
        const Misplaced: i32 = 214
        const Unfitting: i32 = 217

        def status(reason: RegionError) -> i32:
            match reason:
                RegionError.Malformed: Malformed
                RegionError.Stopped: Stopped
                RegionError.Foreign: Foreign
                RegionError.Costly: Costly

        def routing_status(reason: RoutingError) -> i32:
            match reason:
                RoutingError.Malformed: Malformed
                RoutingError.Stopped: Stopped
                RoutingError.Foreign: Foreign
                RoutingError.Costly: Costly
                RoutingError.Unmeasured: Unmeasured
                RoutingError.Unranked: Unranked
                RoutingError.Misplaced: Misplaced
                RoutingError.Unfitting: Unfitting

        def asked(entry: void&, context: uintptr, question: i64, expert: i64, rows: view[i64], cost: mutable f64&) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            entry.call_as[fn(uintptr, i64, i64, i64&, usize, mutable f64&) -> i64](context, question, expert, &rows[0], rows.len, cost) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # Asks about one case.
        def about(entry: void&, context: uintptr, question: i64, expert: i64, row: i64) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            rows: i64[1] = [row]
            cost: mutable f64 = 0.0
            asked(entry, context, question, expert, rows[:], &cost)

        # Has experts proposed for some cases.
        def proposed(entry: void&, context: uintptr, question: i64, expert: i64, rows: view[i64]) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            cost: mutable f64 = 0.0
            asked(entry, context, question, expert, rows, &cost)

        handler static CalledRegions(entry: void&, context: uintptr) for RegionCaller:
            def region(row: i64) -> i64:
                about(entry, context, 0, 0, row)

            def right(expert: i64, row: i64) -> i64:
                about(entry, context, 1, expert, row)

            def propose(rows: view[i64]) -> i64:
                proposed(entry, context, 2, 0, rows)

            def refine(expert: i64, rows: view[i64]) -> i64:
                proposed(entry, context, 3, expert, rows)

            def describe(expert: i64, cost: mutable f64&) -> i64:
                nothing: i64[1] = [-1]
                asked(entry, context, 4, expert, nothing[:], cost)

        # The signal of a case, and whether the expert in use fails on it.
        def signalled(entry: void&, context: uintptr, rows: view[i64], fails: mutable bool&) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            failed: mutable f64 = 0.0
            signal: i64 = asked(entry, context, 5, 0, rows, &failed)
            fails <- failed != 0.0
            signal

        handler static CalledRouting(entry: void&, context: uintptr) for RoutingCaller:
            def signal(row: i64, fails: mutable bool&) -> i64:
                rows: i64[1] = [row]
                signalled(entry, context, rows[:], fails)

            def learn(most: i64) -> i64:
                about(entry, context, 6, most, -1)

            def fits(measurement: i64) -> i64:
                about(entry, context, 7, measurement, -1)

            def measured(measurement: i64, row: i64, value: mutable f64&) -> i64:
                rows: i64[1] = [row]
                asked(entry, context, 8, measurement, rows[:], value)

        def made(cases: i64, limits: RegionLimits&, ask: void&, context: uintptr) -> HeldOffers error[RegionError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can RegionCaller with CalledRegions(ask, context):
                nothing: darray[i64] = []
                uncut: darray[f64] = []
                offered: RegionOffers = try RegionProposals::proposed(cases, limits)
                return held(&offered, nothing[:], uncut[:])

        def routed(cases: i64, given: i64, limits: RoutingLimits&, ask: void&, rank: void&, context: uintptr) -> HeldOffers error[RoutingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can RoutingCaller with CalledRouting(ask, context):
                can IntervalCaller with IntervalInterface::CalledIntervals(rank, context):
                    can RegionCaller with CalledRegions(ask, context):
                        offered: RoutedOffers = try Routing::offered(cases, given, limits)
                        return held(&offered.offered, routers_used(&offered)[:], boundaries_used(&offered)[:])

        # The measurement of each router used, and where its boundaries and its offers end.
        def routers_used(offered: RoutedOffers&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for place, end in offered.ends.enumerate() |routers: darray[i64] = [], boundaries: i64 = 0| -> routers:
                boundaries <- boundaries + offered.routers[place].last - offered.routers[place].first
                routers.push(offered.routers[place].measurement)
                routers.push(boundaries)
                routers.push(end)

        def boundaries_used(offered: RoutedOffers&) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<offered.ends.count |boundaries: darray[f64] = []| -> boundaries:
                boundaries.extend(offered.boundaries[offered.routers[place].first:offered.routers[place].last])

        def held(made: RegionOffers&, routers: view[i64], boundaries: view[f64]) -> HeldOffers can[Memory.Allocate, Abort.Panic]:
            region memory(1024)
            HeldOffers{
                memory: move memory, pairs: made.offers.values[:].clone(), ends: made.offers.ends[:].clone(), seeds: [expert.seed for expert in made.experts],
                routers: routers.clone(), boundaries: boundaries.clone()
            }

        def region_limits(limits: ElisaAgentRegionLimits&) -> RegionLimits:
            RegionLimits{regions: limits.regions, combinations: limits.combinations, refinements: limits.refinements}

        def routing_limits(limits: ElisaAgentRoutingLimits&) -> RoutingLimits error[IntervalError]:
            RoutingLimits{
                measurements: limits.measurements, routers: limits.routers, screening: limits.screening != 0, intervals: limits.intervals,
                way: try Intervals::way(limits.ranking, limits.placing), regions: region_limits(&limits.regions)
            }

        def write(numbers: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            for place, number in numbers.enumerate() |output|:
                output[place] <- number

        def write_all(offers: HeldOffers&, pairs: mutable view[i64], ends: mutable view[i64], seeds: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Abort.Panic]:
            sizes[0] <- offers.pairs.count.i64()
            sizes[1] <- offers.ends.count.i64()
            sizes[2] <- offers.seeds.count.i64()
            return Small if pairs.len < offers.pairs.count or ends.len < offers.ends.count or seeds.len < offers.seeds.count
            write(offers.pairs[:], pairs)
            write(offers.ends[:], ends)
            write(offers.seeds[:], seeds)
            Success

    public:
        def propose(cases: i64, limits: ElisaAgentRegionLimits&, ask: uintptr, context: uintptr, offers: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or offers.len != 1
            wanted: RegionLimits = region_limits(limits)
            catch made(cases, &wanted, (ask.cast[void&] can Unsafe.PointerCast), context):
                found: Handles::settled[HeldOffers](move found, offers)
                error reason: status(reason)

        def route(cases: i64, given: i64, limits: ElisaAgentRoutingLimits&, ask: uintptr, rank: uintptr, context: uintptr, offers: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or rank == 0 or offers.len != 1
            wanted: RoutingLimits = catch routing_limits(limits):
                way: way
                error _: return Malformed
            catch routed(cases, given, &wanted, (ask.cast[void&] can Unsafe.PointerCast), (rank.cast[void&] can Unsafe.PointerCast), context):
                found: Handles::settled[HeldOffers](move found, offers)
                error reason: routing_status(reason)

        def routers(offers: uintptr, routers: mutable view[i64], boundaries: mutable view[f64], sizes: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if offers == 0 or sizes.len != 2
            sizes[0] <- Handles::at[HeldOffers](offers).routers.count.i64()
            sizes[1] <- Handles::at[HeldOffers](offers).boundaries.count.i64()
            return Small if routers.len.i64() < sizes[0] or boundaries.len.i64() < sizes[1]
            write(Handles::at[HeldOffers](offers).routers[:], routers)
            for place, boundary in Handles::at[HeldOffers](offers).boundaries.enumerate() |boundaries| -> Success:
                boundaries[place] <- boundary

        def offers(offers: uintptr, pairs: mutable view[i64], ends: mutable view[i64], seeds: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if offers == 0 or sizes.len != 3
            write_all(Handles::at[HeldOffers](offers), pairs, ends, seeds, sizes)

        def close(offers: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HeldOffers](offers)

export fn elisa_agent_regions_propose(cases: i64, limits: ElisaAgentRegionLimits&, ask: uintptr, context: uintptr, offers: mutable view[uintptr]) -> i32 = RegionInterface::propose
export fn elisa_agent_regions_route(cases: i64, given: i64, limits: ElisaAgentRoutingLimits&, ask: uintptr, rank: uintptr, context: uintptr, offers: mutable view[uintptr]) -> i32 = RegionInterface::route
export fn elisa_agent_regions_routers(offers: uintptr, routers: mutable view[i64], boundaries: mutable view[f64], sizes: mutable view[i64]) -> i32 = RegionInterface::routers
export fn elisa_agent_regions_offers(offers: uintptr, pairs: mutable view[i64], ends: mutable view[i64], seeds: mutable view[i64], sizes: mutable view[i64]) -> i32 = RegionInterface::offers
export fn elisa_agent_regions_close(offers: uintptr) -> void = RegionInterface::close
