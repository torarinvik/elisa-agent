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

`regions_offers` gives the offers, each as pairs of a region and an expert: `ends` says where each ends in `pairs`. `seeds`
says for every expert which one it goes on from, or 0. `sizes` gets how many numbers there are for `pairs`, `ends` and
`seeds`; status 87 says that they do not fit.
"""
include "./handles.elisa.inc"
include "../regions/proposing.elisa.inc"

struct ElisaAgentRegionLimits layout(c):
    regions: i64
    combinations: i64
    refinements: i64

# The offers that a host holds, and the expert that each one goes on from.
struct HeldOffers:
    memory: owned region
    pairs: darray[i64] @memory
    ends: darray[i64] @memory
    seeds: darray[i64] @memory

module RegionInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Foreign: i32 = 215
        const Costly: i32 = 216

        def status(reason: RegionError) -> i32:
            match reason:
                RegionError.Malformed: Malformed
                RegionError.Stopped: Stopped
                RegionError.Foreign: Foreign
                RegionError.Costly: Costly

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

        def made(cases: i64, limits: RegionLimits&, ask: void&, context: uintptr) -> HeldOffers error[RegionError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can RegionCaller with CalledRegions(ask, context):
                offered: RegionOffers = try RegionProposals::proposed(cases, limits)
                return held(&offered)

        def held(made: RegionOffers&) -> HeldOffers can[Memory.Allocate, Abort.Panic]:
            region memory(1024)
            HeldOffers{memory: move memory, pairs: made.offers.values[:].clone(), ends: made.offers.ends[:].clone(), seeds: [expert.seed for expert in made.experts]}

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
            wanted: RegionLimits = RegionLimits{regions: limits.regions, combinations: limits.combinations, refinements: limits.refinements}
            catch made(cases, &wanted, (ask.cast[void&] can Unsafe.PointerCast), context):
                found: Handles::settled[HeldOffers](move found, offers)
                error reason: status(reason)

        def offers(offers: uintptr, pairs: mutable view[i64], ends: mutable view[i64], seeds: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if offers == 0 or sizes.len != 3
            write_all(Handles::at[HeldOffers](offers), pairs, ends, seeds, sizes)

        def close(offers: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HeldOffers](offers)

export fn elisa_agent_regions_propose(cases: i64, limits: ElisaAgentRegionLimits&, ask: uintptr, context: uintptr, offers: mutable view[uintptr]) -> i32 = RegionInterface::propose
export fn elisa_agent_regions_offers(offers: uintptr, pairs: mutable view[i64], ends: mutable view[i64], seeds: mutable view[i64], sizes: mutable view[i64]) -> i32 = RegionInterface::offers
export fn elisa_agent_regions_close(offers: uintptr) -> void = RegionInterface::close
