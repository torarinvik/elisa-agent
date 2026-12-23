"""
Results of pure experts, kept to be used again (THEORY §28.5, §32.3). A pure expert is a function of its inputs, so what it
gave for some inputs is what it gives for them again. An expert is known by its identity, and its inputs by their digests,
one after another. The host keeps the results themselves by the places that this module gives out.

A claim to be pure is checked where a result is used again: at a rate of its choice the host asks the expert anew and
compares. An expert whose results differ is refuted. Its results are given up, and none of it is kept again.
"""
include "std:elisacore_rng.elisa"
include "./named_places.elisa.inc"
include "./use_order.elisa.inc"

type CheckRate = f64 where value >= 0.0 and value <= 1.0

# What is known of one expert.
struct ExpertChecks:
    checked: mutable i64
    mismatches: mutable i64
    refuted: mutable bool

struct ResultCounts:
    hits: mutable i64
    misses: mutable i64
    stored: mutable i64

struct KeptResults:
    # The experts, and what is known of each by its place.
    experts: mutable NamedPlaces
    checks: mutable darray[ExpertChecks]
    # The results: their names, their experts and the order of their use.
    names: mutable NamedPlaces
    owners: mutable darray[i64]
    uses: mutable UseOrder
    # Below nought there is no limit.
    limit: i64
    rate: CheckRate
    random: mutable Xoshiro256
    dropped: mutable darray[i64]
    counts: mutable ResultCounts

module ResultKeeping:
    private:
        # The name of a result: the place of its expert in eight bytes, and the digests of the inputs.
        def named(expert: i64, inputs: view[u8]) -> darray[u8] can[Memory.Allocate]:
            name: mutable darray[u8] = [((expert.u64() >> (8 * place.u64())) & 255).u8() for place in 0..<8]
            name.extend(inputs)
            name

        def expert_place(kept: mutable KeptResults&, expert: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = Places::of(&kept.experts, expert)
            place if place >= 0 else (met(kept, expert) can Global{Read,Write})

        def met(kept: mutable KeptResults&, expert: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            kept.checks.push(ExpertChecks{checked: 0, mismatches: 0, refuted: false})
            Places::entered(&kept.experts, expert) can Global{Read,Write}

        def given_up(kept: mutable KeptResults&, place: i64) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            UseOrders::left(&kept.uses, place)
            Places::left(&kept.names, place) can Global{Read,Write}
            kept.dropped.push(place)

        def limited(kept: mutable KeptResults&) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            while kept.limit >= 0 and Places::count(&kept.names) > kept.limit |kept|:
                given_up(kept, kept.uses.oldest) can Global{Read,Write}

        # The place of a result that is kept from now on, as the one used last.
        def placed(kept: mutable KeptResults&, expert: i64, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = Places::of(&kept.names, name)
            if place >= 0:
                UseOrders::used(&kept.uses, place)
            place if place >= 0 else (entered(kept, expert, name) can Global{Read,Write})

        def entered(kept: mutable KeptResults&, expert: i64, name: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = Places::entered(&kept.names, name) can Global{Read,Write}
            kept.owners.push(expert) if place == kept.owners.count.i64()
            kept.owners[place] <- expert
            UseOrders::entered(&kept.uses, place)
            place

        # The place of a result, or below nought if it is not kept.
        def found(kept: KeptResults&, expert: view[u8], inputs: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            owner: i64 = Places::of(&kept.experts, expert)
            -1 if owner < 0 else Places::of(&kept.names, named(owner, inputs)[:])

    public:
        # Keeps no more than so many results, the ones used last, or any number if the limit is below nought.
        def opened(limit: i64, rate: CheckRate, seed: u64) -> KeptResults can[Memory.Allocate]:
            KeptResults{experts: Places::none(), checks: [], names: Places::none(), owners: [], uses: UseOrders::empty(), limit: limit, rate: rate, random: xoshiro256_new(seed), dropped: [], counts: ResultCounts{hits: 0, misses: 0, stored: 0}}

        # The place of the result of an expert for some inputs, which is then the one used last, or below nought.
        def looked_up(kept: mutable KeptResults&, expert: view[u8], inputs: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            place: i64 = found(kept, expert, inputs)
            if place < 0:
                kept.counts.misses <- kept.counts.misses + 1
            else:
                kept.counts.hits <- kept.counts.hits + 1
                UseOrders::used(&kept.uses, place)
            place

        # Whether to check the result just found.
        def sampled(kept: mutable KeptResults&) -> bool:
            kept.rate > 0.0 and xoshiro256_next_f64(&kept.random) < kept.rate

        # Keeps a result, and answers its place, or below nought if the expert is refuted.
        def stored(kept: mutable KeptResults&, expert: view[u8], inputs: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = |kept|
                owner: i64 = expert_place(kept, expert) can Global{Read,Write}
                return -1 if kept.checks[owner].refuted
                placed(kept, owner, named(owner, inputs)[:]) can Global{Read,Write}
            kept.counts.stored <- kept.counts.stored + 1
            limited(kept) can Global{Read,Write}
            place

        # Says that no result of an expert is to be used, and gives up those kept.
        def refuted(kept: mutable KeptResults&, expert: view[u8]) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            owner: i64 = expert_place(kept, expert) can Global{Read,Write}
            kept.checks[owner].refuted <- true
            for place in UseOrders::listed(&kept.uses) |kept|:
                if kept.owners[place] == owner:
                    given_up(kept, place) can Global{Read,Write}

        # Takes in whether a result kept was the same as a fresh one. If not, the expert is refuted.
        def checked(kept: mutable KeptResults&, expert: view[u8], alike: bool) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            owner: i64 = expert_place(kept, expert) can Global{Read,Write}
            kept.checks[owner].checked <- kept.checks[owner].checked + 1
            if not alike:
                kept.checks[owner].mismatches <- kept.checks[owner].mismatches + 1
                refuted(kept, expert) can Global{Read,Write}

        def is_refuted(kept: KeptResults&, expert: view[u8]) -> bool can[Abort.Panic]:
            owner: i64 = Places::of(&kept.experts, expert)
            owner >= 0 and kept.checks[owner].refuted

        # Gives up the result used longest ago, of which there is one.
        def oldest_left(kept: mutable KeptResults&) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            requires count(kept) > 0
            given_up(kept, kept.uses.oldest) can Global{Read,Write}

        # Takes in what is known of an expert that was not met yet.
        def known(kept: mutable KeptResults&, expert: view[u8], checks: ExpertChecks) -> void can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            place: i64 = expert_place(kept, expert) can Global{Read,Write}
            kept.checks[place] <- checks

        # The places given up since the last call, whose results the host lets go.
        def let_go(kept: mutable KeptResults&) -> darray[i64] can[Memory.Allocate]:
            places: darray[i64] = kept.dropped.clone()
            kept.dropped.clear()
            places

        def count(kept: KeptResults&) -> i64:
            Places::count(&kept.names)
