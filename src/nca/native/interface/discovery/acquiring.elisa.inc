"""
The C interface of acquiring bridges, heads, companions and quotients (THEORY §36.40 to §36.70, `discovery/`).

The caller has the experts, what fits them and the cases, and numbers each from 0. `bridges_complete` and `heads_search` ask

    int64_t ask(uintptr_t context, int64_t question, int64_t first, int64_t second, int64_t third)

and an answer below 0 ends the call with status 202.

`bridges_complete` bridges from what sources say to what teachers do, and completes the routes with consumers. `sources` has 1
where a source takes the inputs, `said` the number of the type that a teacher says and `taken` of that which a consumer takes,
below 0 for none. `routes` gets how many routes there were. The questions are

    0   Fit a bridge from source `first` to teacher `second` in the way `third`. What is its number?
    1   Take up the route of bridge `first` and consumer `second`. 1.

`heads_search` fits heads on what features say, and has features refined of which no head is right on every case. `features`
gets how many features there were. `double price(uintptr_t context, int64_t head)` says what a head costs. The questions are

    0   Fit at most `second` heads on feature `first`. How many are there?
    1   Is head `first` of the feature in hand right on case `second`? 1 or 0.
    2   Propose at most `third` features in place of `first`, whose best head is `second` or -1. How many are there? They have
        the numbers after those of the features there were.

`companions_refine` finds the sets of companions with which a feature tells the labels apart better than alone, the best first.
`keys` has what the feature says of the cases and `labels` what they are, by numbers below that of the cases, and

    int64_t observe(uintptr_t context, int64_t companion, int64_t *answers, size_t count)

writes such numbers for what a companion says, and answers 1. `ends` gets where each set ends in `companions`, and `sizes` how
many sets and how many companions of them all there are; status 87 says that these do not fit.

`quotient_fit` makes one of all keys that most often have the same label. The keys are numbers from 0 on, each of which occurs.
`written` has each as canonical JSON, whose bytes give the order of the keys, and `ends` where each ends in it. `codes` gets
the code of each key, `fallback` that of any other key, and `digest` the 32 bytes of the SHA-256 of the quotient as it is
stored: the canonical JSON of an object with the `fallback` and the `table`, a list of pairs of a key and its code.
"""
include "../../discovery/bridging.elisa.inc"
include "../../discovery/heads.elisa.inc"
include "../../discovery/companions.elisa.inc"
include "../../discovery/quotients.elisa.inc"
include "std:sha256.elisa"

struct ElisaAgentBridgeRule layout(c):
    # How many ways of fitting there are, how many routes there may be, and whether the routes of a pair and a way share a bridge.
    ways: i64
    most: i64
    shared: u32

struct ElisaAgentHeadRule layout(c):
    # How many features there are to begin with and may ever be.
    features: i64
    most_features: i64
    # How many heads there may be for each, how many times features are refined, and how many cases there are.
    most_heads: i64
    most_refinements: i64
    cases: i64

struct ElisaAgentCompanionRule layout(c):
    companions: i64
    # How many may be taken together, how many sets may be tried and how many are wanted.
    together: i64
    tried: i64
    wanted: i64
    # Whether companions are observed only when a set has them, and the search ends with as many perfect sets as are wanted.
    early: u32

module AcquiringInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        def asked(entry: void&, context: uintptr, question: i64, first: i64, second: i64, third: i64) -> i64 can[Unsafe.PointerCast]:
            entry.call_as[fn(uintptr, i64, i64, i64, i64) -> i64](context, question, first, second, third)

        handler static CalledBridges(entry: void&, context: uintptr) for BridgeCaller:
            def fit(source: i64, teacher: i64, way: i64) -> i64:
                asked(entry, context, 0, source, teacher, way) can[Unsafe.PointerCast]

            def complete(bridge: i64, consumer: i64) -> i64:
                asked(entry, context, 1, bridge, consumer, -1) can[Unsafe.PointerCast]

        handler static CalledHeads(entry: void&, price: void&, context: uintptr) for HeadCaller:
            def fit(feature: i64, most: i64) -> i64:
                asked(entry, context, 0, feature, most, -1) can[Unsafe.PointerCast]

            def right(head: i64, case: i64) -> i64:
                asked(entry, context, 1, head, case, -1) can[Unsafe.PointerCast]

            def cost(head: i64) -> f64:
                price.call_as[fn(uintptr, i64) -> f64](context, head) can[Unsafe.PointerCast]

            def refine(feature: i64, head: i64, most: i64) -> i64:
                asked(entry, context, 2, feature, head, most) can[Unsafe.PointerCast]

        handler static CalledCompanions(entry: void&, context: uintptr) for CompanionCaller:
            def observe(companion: i64, answers: mutable view[i64]) -> i64:
                entry.call_as[fn(uintptr, i64, mutable i64&, usize) -> i64](context, companion, &answers[0], answers.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def bridged(offered: Bridgeable&, rule: BridgeRule&, ask: void&, context: uintptr) -> i64 error[BridgeError] can[Abort.Panic, Unsafe.PointerCast]:
            can BridgeCaller with CalledBridges(ask, context):
                return try Bridging::routes(offered, rule)

        def searched(rule: HeadRule&, ask: void&, price: void&, context: uintptr) -> i64 error[HeadError] can[Unsafe.PointerCast]:
            can HeadCaller with CalledHeads(ask, price, context):
                return try HeadSearch::searched(rule)

        def refined(keys: view[i64], labels: view[i64], rule: CompanionRule&, observe: void&, context: uintptr) -> NumberRows error[CompanionError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can CompanionCaller with CalledCompanions(observe, context):
                return try Companions::refined(keys, labels, rule)

        def write(numbers: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            for place, number in numbers.enumerate() |output|:
                output[place] <- number

        # Whether each key ends after the one before it, and the last with the bytes.
        def follow_on(ends: view[i64], bytes: i64) -> bool can[Abort.Panic]:
            for end in ends |last: i64 = 0| -> last == bytes:
                return false if end <= last
                last <- end

        def given(quotient: Quotient&, keys: WrittenKeys&, order: view[i64], codes: mutable view[i64], fallback: mutable view[i64], digest: mutable view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            write(quotient.codes[:], codes)
            fallback[0] <- quotient.fallback
            hashed: u8[32] = Sha256::digest(Quotients::written(keys, order, quotient)[:])
            for place, byte in hashed[:].enumerate() |digest|:
                digest[place] <- byte

    public:
        def complete(sources: view[u8], said: view[i64], taken: view[i64], rule: ElisaAgentBridgeRule&, ask: uintptr, context: uintptr, routes: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or routes.len != 1
            offered: Bridgeable = Bridgeable{sources: sources, said: said, taken: taken}
            wanted: BridgeRule = BridgeRule{ways: rule.ways, most: rule.most, shared: rule.shared != 0}
            catch bridged(&offered, &wanted, (ask.cast[void&] can Unsafe.PointerCast), context):
                count:
                    routes[0] <- count
                    Success
                error reason: Malformed if reason == BridgeError.Malformed else Stopped

        def search(rule: ElisaAgentHeadRule&, ask: uintptr, price: uintptr, context: uintptr, features: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if ask == 0 or price == 0 or features.len != 1
            wanted: HeadRule = HeadRule{features: rule.features, most_features: rule.most_features, most_heads: rule.most_heads, most_refinements: rule.most_refinements, cases: rule.cases}
            catch searched(&wanted, (ask.cast[void&] can Unsafe.PointerCast), (price.cast[void&] can Unsafe.PointerCast), context):
                count:
                    features[0] <- count
                    Success
                error reason: Malformed if reason == HeadError.Malformed else Stopped

        def refine(keys: view[i64], labels: view[i64], rule: ElisaAgentCompanionRule&, observe: uintptr, context: uintptr, companions: mutable view[i64], ends: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if observe == 0 or sizes.len != 2
            wanted: CompanionRule = CompanionRule{companions: rule.companions, together: rule.together, tried: rule.tried, wanted: rule.wanted, early: rule.early != 0}
            catch refined(keys, labels, &wanted, (observe.cast[void&] can Unsafe.PointerCast), context):
                sets:
                    sizes[0] <- sets.ends.count.i64()
                    sizes[1] <- sets.values.count.i64()
                    return Small if ends.len < sets.ends.count or companions.len < sets.values.count
                    write(sets.ends[:], ends)
                    write(sets.values[:], companions)
                    Success
                error reason: Malformed if reason == CompanionError.Malformed else Stopped

        def fit(keys: view[i64], labels: view[i64], written: view[u8], ends: view[i64], codes: mutable view[i64], fallback: mutable view[i64], digest: mutable view[u8]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if codes.len != ends.len or fallback.len != 1 or digest.len != 32
            return Malformed if not follow_on(ends, written.len.i64())
            held: WrittenKeys = WrittenKeys{bytes: written.clone(), ends: ends.clone()}
            order: darray[i64] = Quotients::ordered(&held)
            catch Quotients::fitted(keys, labels, order[:], labels.len.i64()):
                quotient:
                    given(&quotient, &held, order[:], codes, fallback, digest)
                    Success
                error _: Malformed

export fn elisa_agent_bridges_complete(sources: view[u8], said: view[i64], taken: view[i64], rule: ElisaAgentBridgeRule&, ask: uintptr, context: uintptr, routes: mutable view[i64]) -> i32 = AcquiringInterface::complete
export fn elisa_agent_heads_search(rule: ElisaAgentHeadRule&, ask: uintptr, price: uintptr, context: uintptr, features: mutable view[i64]) -> i32 = AcquiringInterface::search
export fn elisa_agent_companions_refine(keys: view[i64], labels: view[i64], rule: ElisaAgentCompanionRule&, observe: uintptr, context: uintptr, companions: mutable view[i64], ends: mutable view[i64], sizes: mutable view[i64]) -> i32 = AcquiringInterface::refine
export fn elisa_agent_quotient_fit(keys: view[i64], labels: view[i64], written: view[u8], ends: view[i64], codes: mutable view[i64], fallback: mutable view[i64], digest: mutable view[u8]) -> i32 = AcquiringInterface::fit
