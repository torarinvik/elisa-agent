"""
The pools that sampled admission draws a store's cases from (THEORY §43.7). Every route has its cases in the order they
are to be drawn, and how many of them were.
"""
include "./store.elisa.inc"

struct SampleTerms:
    # The loss rate an admitted version exceeds on a route only with chance RISK, over all decisions.
    tolerance: f64
    risk: f64

struct SamplePool:
    cases: mutable darray[i64]
    # Whether cases were ever added for the route, even none.
    met: mutable bool

struct SamplePools:
    terms: SampleTerms
    # The shuffle's state.
    state: mutable darray[u32]
    pools: mutable darray[SamplePool]
    # How many cases of each route were drawn, and then the decisions made.
    positions: mutable darray[i64]
    # The positions that a trial moves in place of those.
    trial: mutable darray[i64]
    # One bit for each case of the store: whether a pool holds it or held it.
    membership: mutable darray[u8]
    # The pools one after another, as a decision reads them, and whether they are as the pools are.
    order: mutable darray[i64]
    ends: mutable darray[i64]
    whole: mutable bool

module SampledPools:
    private:
        const StateWords: usize = 625

        def laid_out(pools: mutable SamplePools&) -> void can[Memory.Allocate, Abort.Panic]:
            pools.order.clear()
            pools.ends.clear()
            for place in 0..<pools.pools.count |pools|:
                pools.order.extend(pools.pools[place].cases[:])
                pools.ends.push(pools.order.count.i64())
            pools.whole <- true

        def joined(pools: mutable SamplePools&, route: i64, cases: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            pools.pools[route].cases.extend(cases)
            pools.pools[route].met <- true
            pools.whole <- pools.whole and cases.len == 0

        def sampling(pools: SamplePools&, store: ReplayStore&) -> Sampling:
            Sampling{capacity: store.terms.capacity, confidence: store.terms.confidence, tolerance: pools.terms.tolerance, risk: pools.terms.risk}

    public:
        def terms_fit(terms: SampleTerms) -> bool:
            terms.tolerance > 0.0 and terms.tolerance < 1.0 and terms.risk > 0.0 and terms.risk < 1.0

        # A shuffle that starts from the state WORDS, or that WORDS are the seed of.
        def empty(terms: SampleTerms, words: view[u32], started: bool) -> SamplePools error[StoreError] can[Memory.Allocate, Abort.Panic]:
            requires terms_fit(terms)
            state: mutable darray[u32] = words.clone() if started else [0.u32() for _ in 0..<StateWords]
            raise StoreError.Shape if words.len == 0 or not (Grouping::valid_shuffle(state[:]) if started else Grouping::seed_shuffle_words(words, state[:]))
            SamplePools{terms: terms, state: state, pools: [], positions: [0], trial: [], membership: [], order: [], ends: [], whole: true}

        # Give routes and cases that came to the store since the last call their places here.
        def grown(pools: mutable SamplePools&, store: ReplayStore&) -> void can[Memory.Allocate, Abort.Panic]:
            for _ in pools.pools.count..<store.routes.places.count / 2 |pools|:
                pools.pools.push(SamplePool{cases: [], met: false})
                pools.positions.push(pools.positions[pools.positions.count - 1])
                pools.positions[pools.positions.count - 2] <- 0
                pools.whole <- false
            for _ in pools.membership.count..<(store.cases.owners.count + 7) / 8 |pools|:
                pools.membership.push(0)

        # Put cases of a route behind its others, in a random order. One it had before is not added again.
        def added(pools: mutable SamplePools&, store: ReplayStore&, route: i64, cases: view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            requires StoreParts::is_route(store, route)
            grown(pools, store)
            region scratch(4096):
                batch: mutable darray[i64] = cases.clone()
                count: usize = try Native::pool_cases(route, store.cases.owners[:], pools.membership[:], batch[:], pools.state[:])
                joined(pools, route, batch[:count])

        # The same with the COUNT cases that were retained last.
        def latest_added(pools: mutable SamplePools&, store: ReplayStore&, route: i64, count: usize) -> void error[EpisodeError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            requires StoreParts::is_route(store, route)
            grown(pools, store)
            region scratch(4096):
                batch: mutable darray[i64] = [0 for _ in 0..<count]
                kept: usize = try Native::pool_suffix(route, store.cases.owners[:], pools.membership[:], batch[:], pools.state[:])
                joined(pools, route, batch[:kept])

        # Take cases out of a route's pool, for good if they are to be retired. Gives how many were not drawn yet.
        def withdrawn(pools: mutable SamplePools&, store: ReplayStore&, route: i64, cases: view[i64], retire: bool) -> i64 error[EpisodeError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            requires StoreParts::is_route(store, route)
            grown(pools, store)
            before: i64 = remaining(pools, route)
            shortened(pools, route, try taken_out(pools, store, route, cases, retire))
            before - remaining(pools, route)

        def remaining(pools: SamplePools&, route: i64) -> i64 can[Abort.Panic]:
            pools.pools[route].cases.count.i64() - pools.positions[route]

        # Decide encoded proposals in order, and give the cases drawn. A trial leaves every case undrawn.
        def decided(pools: mutable SamplePools&, store: mutable ReplayStore&, candidates: view[i64], losses: mutable view[i64], verdicts: mutable view[i64], trial: bool) -> i64 error[EpisodeError] can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            grown(pools, store)
            laid_out(pools) if not pools.whole
            pools.trial.clear()
            pools.trial.extend(pools.positions[:])
            try drawn(Pools{cases: pools.order[:], ends: pools.ends[:]}, sampling(pools, store), store, candidates, pools.trial[:] if trial else pools.positions[:], losses, verdicts) can Global{Read,Write}

    private:
        def taken_out(pools: mutable SamplePools&, store: ReplayStore&, route: i64, cases: view[i64], retire: bool) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Native::withdraw_cases(route, store.cases.owners[:], pools.membership[:], pools.pools[route].cases[:], pools.positions[:], cases, retire)

        def shortened(pools: mutable SamplePools&, route: i64, kept: usize) -> void can[Memory.Allocate, Abort.Panic]:
            pools.whole <- pools.whole and kept == pools.pools[route].cases.count
            pools.pools[route].cases.resize(kept)

        def drawn(pools: Pools, terms: Sampling, store: mutable ReplayStore&, candidates: view[i64], positions: mutable view[i64], losses: mutable view[i64], verdicts: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            (try Native::sample(StoreParts::versions_of(store), store.routes.places[:], candidates, StoreParts::cases_of(store), pools, terms, positions, losses, store.cases.outcomes[:], verdicts) can Global{Read,Write}).cases
