"""
Admission on fresh retained cases (THEORY §43.7). Every route has a pool of cases in the order they are to be drawn. A
decision draws as many unused cases from every route it affects as its share of the risk needs, and each is used up once
drawn, whatever comes of it. Routes and cases are the host's numbers.
"""
include "./sample_sizes.elisa.inc"
include "../memory/ledger.elisa.inc"
include "../learning/learner_bytes.elisa.inc"
include "../public/evidence/sampled_types.elisa"
include "std:elisacore_rng.elisa"

struct PoolCase:
    number: i64
    # Whether the trusted version got it right.
    right: bool

struct RoutePool:
    route: i64
    cases: mutable darray[PoolCase]
    drawn: mutable usize

struct RoutePools:
    terms: SampledTerms
    pools: mutable darray[RoutePool]
    # What is known of each route's cases: 0 wrong and 1 right for a kept one, 2 for one drawn and then taken away.
    known: mutable PageLedger
    kept: mutable i64
    decisions: mutable i64
    # What shuffles the cases that come.
    generator: mutable Xoshiro256

# A decision's place in the budget, or -1 where a pool is too short and nothing was drawn, and the cases of each route.
struct PoolDraw:
    decision: i64
    cases: i64

module PoolBooks:
    private:
        const Retired: i64 = 2

        # The place of a route's pool, or -1.
        def place_of(pools: RoutePools&, route: i64) -> i64 can[Abort.Panic]:
            # Routes that are numbered as they come stand at their own number.
            return route if route >= 0 and route < pools.pools.count.i64() and pools.pools[route].route == route
            for place, pool in pools.pools.enumerate():
                return place.i64() if pool.route == route
            -1

        # What is known of a route's case, or -1.
        def standing(pools: RoutePools&, route: i64, number: i64) -> i64 can[Abort.Panic]:
            row: i64 = PageLedgers::known_row(&pools.known, route, number)
            pools.known.rows[row].size if row >= 0 else -1

        # Which rows are new, where all go together with what is known and there is room.
        def fresh_rows(pools: RoutePools&, routes: view[i64], ends: view[i64], numbers: view[i64], right: view[u8]) -> darray[bool] error[SampledGateError] can[Memory.Allocate, Abort.Panic]:
            for place, stop in ends.enumerate() |fresh: darray[bool] = [], total: i64 = pools.kept| -> fresh:
                raise SampledGateError.Shape if stop < fresh.count.i64() or stop > numbers.len.i64()
                for row in fresh.count..<stop.usize() |fresh, total|:
                    held: i64 = standing(pools, routes[place], numbers[row])
                    raise SampledGateError.Disagree if held >= 0 and held != Retired and held != (1 if right[row] != 0 else 0)
                    fresh.push(held < 0)
                    total += 1 if held < 0 else 0
                raise SampledGateError.Full if total > pools.terms.most

        # Put the new cases into the routes' pools, making a pool for a route that has none.
        def filed(pools: mutable RoutePools&, routes: view[i64], ends: view[i64], numbers: view[i64], right: view[u8], fresh: view[bool], room: mutable view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for place, route in routes.enumerate() |pools, room|:
                if place_of(pools, route) < 0:
                    pools.pools.push(RoutePool{route: route, cases: [], drawn: 0})
                appended(pools, place_of(pools, route).usize(), ends[place - 1].usize() if place > 0 else 0, ends[place].usize(), numbers, right, fresh, room)

        # Put a route's new cases behind its others, in a random order. ROOM holds the rows of a batch.
        def appended(pools: mutable RoutePools&, place: usize, first: usize, stop: usize, numbers: view[i64], right: view[u8], fresh: view[bool], room: mutable view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            count: usize =
                for row in first..<stop |room, count: usize = 0| -> count:
                    room[count] <- row.i64()
                    count += 1 if fresh[row] else 0
            if count > 1:
                xoshiro256_shuffle_i64(&pools.generator, room[0:count])
            for row in room[0:count] |pools|:
                pools.pools[place].cases.push(PoolCase{number: numbers[row], right: right[row] != 0})
                _ = PageLedgers::hold(&pools.known, pools.pools[place].route, numbers[row], 1 if right[row] != 0 else 0)
            pools.kept <- pools.kept + count.i64()

    public:
        def terms_fit(terms: SampledTerms) -> bool:
            terms.tolerance > 0.0 and terms.tolerance < 1.0 and terms.risk > 0.0 and terms.risk < 1.0 and terms.most >= 0

        # Pools whose cases the generator puts into the order in which they are to be drawn.
        def empty(terms: SampledTerms, generator: Xoshiro256) -> RoutePools can[Memory.Allocate, Abort.Panic]:
            requires terms_fit(terms)
            RoutePools{terms: terms, pools: [], known: PageLedgers::empty(), kept: 0, decisions: 0, generator: generator}

        # Add cases of several routes, whose rows end where ENDS says, or none of them. A route may be added without any.
        # A route is named once, and in one route each case once.
        def admitted(pools: mutable RoutePools&, routes: view[i64], ends: view[i64], numbers: view[i64], right: view[u8]) -> void error[SampledGateError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            raise SampledGateError.Shape if ends.len != routes.len or right.len != numbers.len
            region scratch(4096):
                fresh: darray[bool] = try fresh_rows(pools, routes, ends, numbers, right)
                room: mutable darray[i64] = [0 for _ in numbers]
                filed(pools, routes, ends, numbers, right, fresh[:], room[:])

        # How many cases of a route were drawn and how many not, or -1 for a route without a pool.
        def drawn(pools: RoutePools&, route: i64) -> i64 can[Abort.Panic]:
            place: i64 = place_of(pools, route)
            pools.pools[place].drawn.i64() if place >= 0 else -1

        def unused(pools: RoutePools&, route: i64) -> i64 can[Abort.Panic]:
            place: i64 = place_of(pools, route)
            (pools.pools[place].cases.count - pools.pools[place].drawn).i64() if place >= 0 else -1

        # Some of a route's cases, in pool order.
        def cases_of(pools: RoutePools&, route: i64, first: i64, count: i64) -> darray[PoolCase] error[SampledGateError] can[Memory.Allocate, Abort.Panic]:
            place: i64 = place_of(pools, route)
            return [] if place < 0
            raise SampledGateError.Shape if first < 0 or count < 0 or first + count > pools.pools[place].cases.count.i64()
            [case for case in pools.pools[place].cases[first.usize():(first + count).usize()]]

        # Whether any pool has the case, or had it when it was drawn.
        def remembers(pools: RoutePools&, number: i64) -> bool can[Abort.Panic]:
            any pool in pools.pools where PageLedgers::known_row(&pools.known, pool.route, number) >= 0

        # How many cases the next decision draws from each of COUNT routes.
        def needed(pools: RoutePools&, count: i64) -> i64 error[SampledGateError]:
            cases: i64 =
                level: f64 = SampleSizes::share(SampleSizes::decision_level(pools.terms.risk, pools.decisions), count)
                raise SampledGateError.Limit if level <= 0.0
                SampleSizes::required_cases(pools.terms.tolerance, level)
            raise SampledGateError.Limit if cases < 0
            cases

        # Draw for one decision about these routes, each named once. The cases drawn are the last of each route's drawn.
        def draw(pools: mutable RoutePools&, routes: view[i64]) -> PoolDraw error[SampledGateError] can[Abort.Panic]:
            raise SampledGateError.Shape if routes.len == 0
            cases: i64 = try needed(pools, routes.len.i64())
            return PoolDraw{decision: -1, cases: cases} if (any route in routes where unused(pools, route) < cases)
            pools.decisions <- pools.decisions + 1
            for route in routes |pools|:
                pools.pools[place_of(pools, route)].drawn <- pools.pools[place_of(pools, route)].drawn + cases.usize()
            PoolDraw{decision: pools.decisions - 1, cases: cases}

        # Take cases out of every pool. LOST receives how many unused ones each pool loses, in the order the routes came.
        # A drawn one cannot be made fresh by adding it again, and an unused one may be.
        def withdrawn(pools: mutable RoutePools&, numbers: view[i64], lost: mutable view[i64]) -> void error[SampledGateError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            raise SampledGateError.Shape if lost.len != pools.pools.count
            region scratch(4096):
                gone: PageLedger = named_once(numbers)
                lost[0:pools.pools.count] <- [without(pools, place, &gone) for place in 0..<pools.pools.count]

        # The pools as numbers, behind what is written already.
        def saved(output: mutable darray[u8], pools: RoutePools&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            written: darray[u8] =
                head: darray[u8] = LearnerBytes::with_number(LearnerBytes::with_numbers(output, settings(pools)[:]), pools.pools.count.i64())
                for pool in pools.pools |written: darray[u8] = head| -> written:
                    written <- LearnerBytes::with_number(LearnerBytes::with_number(written, pool.route), pool.drawn.i64())
                    written <- LearnerBytes::with_numbers(written, [case.number for case in pool.cases][:])
                    written <- LearnerBytes::with_flags(written, [(1.u8() if case.right else 0) for case in pool.cases][:])
            LearnerBytes::with_numbers(written, retired(pools)[:])

        # The pools that such numbers say, which are the last in a body.
        def resumed(body: view[u8], place: mutable usize&) -> RoutePools error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            pools: mutable RoutePools = try unfilled((try LearnerBytes::numbers_at(body, place))[:])
            _ = |place, pools|
                for _ in 0..<try LearnerBytes::number_at(body, place) |place, pools|:
                    try pool_resumed(&pools, body, place)
                retired: darray[i64] = try LearnerBytes::numbers_at(body, place)
                raise SavedLearnerError.Damaged if place != body.len or retired.count % 2 != 0 or pools.kept > pools.terms.most
                for row in 0..<retired.count / 2 |pools|:
                    try known_again(&pools, retired[2 * row], retired[2 * row + 1], Retired)
            pools

    private:
        # The terms, the decisions made and the state of the generator.
        def settings(pools: RoutePools&) -> i64[8]:
            state: Xoshiro256 = pools.generator
            [learner_number_bits(pools.terms.tolerance).i64(), learner_number_bits(pools.terms.risk).i64(), pools.terms.most, pools.decisions, state.s0.i64(), state.s1.i64(), state.s2.i64(), state.s3.i64()]

        # Pools without cases that have such settings.
        def unfilled(settings: view[i64]) -> RoutePools error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if settings.len != 8 or settings[3] < 0
            pools: mutable RoutePools =
                generator: Xoshiro256 = Xoshiro256{s0: settings[4].u64(), s1: settings[5].u64(), s2: settings[6].u64(), s3: settings[7].u64()}
                empty(SampledTerms{tolerance: learner_number(settings[0].u64()), risk: learner_number(settings[1].u64()), most: settings[2]}, generator)
            raise SavedLearnerError.Damaged if not terms_fit(pools.terms)
            pools.decisions <- settings[3]
            pools

        # The route and the number of each case that was drawn and then taken away.
        def retired(pools: RoutePools&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for row in PageLedgers::in_order(&pools.known) |found: darray[i64] = []| -> found:
                if pools.known.rows[row].size == Retired:
                    found.extend([pools.known.rows[row].channel, pools.known.rows[row].address])

        def pool_resumed(pools: mutable RoutePools&, body: view[u8], place: mutable usize&) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            route: i64 = try LearnerBytes::number_at(body, place)
            drawn: i64 = try LearnerBytes::number_at(body, place)
            numbers: darray[i64] = try LearnerBytes::numbers_at(body, place)
            right: darray[u8] = try LearnerBytes::flags_at(body, place)
            raise SavedLearnerError.Damaged if place_of(pools, route) >= 0 or right.count != numbers.count or drawn < 0 or drawn > numbers.count.i64()
            _ = |pools|
                for row, number in numbers.enumerate() |pools|:
                    try known_again(pools, route, number, 1 if right[row] != 0 else 0)
                pools.pools.push(RoutePool{route: route, cases: [PoolCase{number: number, right: right[row] != 0} for row, number in numbers.enumerate()], drawn: drawn.usize()})
                pools.kept <- pools.kept + numbers.count.i64()

        def known_again(pools: mutable RoutePools&, route: i64, number: i64, standing: i64) -> void error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if PageLedgers::known_row(&pools.known, route, number) >= 0
            _ = PageLedgers::hold(&pools.known, route, number, standing)

        def named_once(numbers: view[i64]) -> PageLedger can[Memory.Allocate, Abort.Panic]:
            for number in numbers |named: PageLedger = PageLedgers::empty()| -> named:
                if PageLedgers::held_row(&named, 0, number) < 0:
                    _ = PageLedgers::hold(&named, 0, number, 0)

        # A pool without some cases. Gives how many unused ones went.
        def without(pools: mutable RoutePools&, place: usize, gone: PageLedger&) -> i64 can[Memory.Allocate, Abort.Panic]:
            kept, lost = |pools|
                route: i64 = pools.pools[place].route
                before: usize = pools.pools[place].drawn
                for row in 0..<pools.pools[place].cases.count |pools, kept: usize = 0, lost: i64 = 0| -> (kept, lost):
                    if PageLedgers::held_row(gone, 0, pools.pools[place].cases[row].number) >= 0:
                        forgotten(pools, route, pools.pools[place].cases[row].number, row < before)
                        if row < before:
                            pools.pools[place].drawn <- pools.pools[place].drawn - 1
                        else:
                            lost += 1
                    else:
                        pools.pools[place].cases[kept] <- pools.pools[place].cases[row]
                        kept += 1
            pools.pools[place].cases.resize(kept)
            lost

        def forgotten(pools: mutable RoutePools&, route: i64, number: i64, drawn: bool) -> void can[Memory.Allocate, Abort.Panic]:
            pools.kept <- pools.kept - 1
            if drawn:
                pools.known.rows[PageLedgers::known_row(&pools.known, route, number)].size <- Retired
            else:
                PageLedgers::leave(&pools.known, PageLedgers::held_row(&pools.known, route, number), 0)
