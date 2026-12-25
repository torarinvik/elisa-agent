"""
Ways of writing an answer and the credit that each has at each place (THEORY §82.9–82.15).

TablePlaces, ways, their parts and the slots of parts are the caller's, numbered from 0 in the order in which it names them.
Place 0 stands for anywhere. A place lies in wider ones, the nearest first, and the widest of these is its group.
"""
include "../planner/rows.elisa.inc"

# How belief is drawn towards the first guess, as the caller sets it.
struct CreditRule:
    # How many cases the belief at a wider place, or the first guess, counts for.
    weight: f64
    # How many times the credit is shared anew after new cases.
    rounds: i64
    # What a way is believed less at first for each time fewer that a case bore it out.
    chance: f64
    # Whether ways are made of parts, and how many parts of a slot the first guess of a part then counts for.
    parted: bool
    hold: f64

struct CreditNames:
    # The places that each place lies in.
    wider: mutable NumberRows
    # The parts of each way, the slot of each part, and what each way, or with parts each part, is believed at first.
    parts: mutable NumberRows
    slots: mutable darray[i64]
    first: mutable darray[f64]

# The credit of ways at places and the cases seen at each place, in the order in which they were first given. The maps
# give an entry's number, or -1 where it was taken away again.
struct CreditTable:
    places: mutable darray[i64]
    ways: mutable darray[i64]
    shares: mutable darray[f64]
    entries: mutable NumberMap
    seen_places: mutable darray[i64]
    counts: mutable darray[f64]
    seen: mutable NumberMap

module TablePlaces:
    public:
        def count(names: CreditNames&) -> i64:
            names.wider.ends.count.i64()

        # The widest place that a place lies in, or the place itself.
        def group(names: CreditNames&, place: i64) -> i64 can[Abort.Panic]:
            wider: view[i64] = Rows::row(&names.wider, place)
            wider[wider.len - 1] if wider.len > 0 else place

        # Whether a place is another or lies in it.
        def within(names: CreditNames&, place: i64, other: i64) -> bool can[Abort.Panic]:
            place == other or other == 0 or any wide in Rows::row(&names.wider, place) where wide == other

module Credits:
    private:
        # The most places or ways.
        const Most: i64 = 2147483648

        def key(place: i64, way: i64) -> i64:
            requires place >= 0 and way >= 0
            place * Most + way

    public:
        def empty() -> CreditTable can[Memory.Allocate]:
            CreditTable{places: [], ways: [], shares: [], entries: NumberMaps::empty(), seen_places: [], counts: [], seen: NumberMaps::empty()}

        def clear(table: mutable CreditTable&) -> void can[Memory.Allocate, Abort.Panic]:
            table.places.resize(0)
            table.ways.resize(0)
            table.shares.resize(0)
            table.seen_places.resize(0)
            table.counts.resize(0)
            NumberMaps::clear(&table.entries)
            NumberMaps::clear(&table.seen)

        # The entry of a way at a place, or -1.
        def entry(table: CreditTable&, place: i64, way: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&table.entries, key(place, way), -1)

        def share(table: CreditTable&, place: i64, way: i64) -> f64 can[Abort.Panic]:
            at: i64 = entry(table, place, way)
            table.shares[at] if at >= 0 else 0.0

        # The entry of the cases seen at a place, or -1.
        def seen_entry(table: CreditTable&, place: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&table.seen, place, -1)

        def count(table: CreditTable&, place: i64) -> f64 can[Abort.Panic]:
            at: i64 = seen_entry(table, place)
            table.counts[at] if at >= 0 else 0.0

        def add_share(table: mutable CreditTable&, place: i64, way: i64, share: f64) -> void can[Memory.Allocate, Abort.Panic]:
            _ = |table|
                at: i64 = entry(table, place, way)
                if at >= 0:
                    table.shares[at] <- table.shares[at] + share
                    return
            NumberMaps::put(&table.entries, key(place, way), table.shares.count.i64())
            table.places.push(place)
            table.ways.push(way)
            table.shares.push(share)

        def add_count(table: mutable CreditTable&, place: i64, count: f64) -> void can[Memory.Allocate, Abort.Panic]:
            _ = |table|
                at: i64 = seen_entry(table, place)
                if at >= 0:
                    table.counts[at] <- table.counts[at] + count
                    return
            NumberMaps::put(&table.seen, place, table.counts.count.i64())
            table.seen_places.push(place)
            table.counts.push(count)

        # Takes away the entries and the counts given after the first of each.
        def cut(table: mutable CreditTable&, entries: usize, counts: usize) -> void can[Memory.Allocate, Abort.Panic]:
            for at in entries..<table.shares.count |table|:
                NumberMaps::put(&table.entries, key(table.places[at], table.ways[at]), -1)
            for at in counts..<table.counts.count |table|:
                NumberMaps::put(&table.seen, table.seen_places[at], -1)
            table.places.resize(entries)
            table.ways.resize(entries)
            table.shares.resize(entries)
            table.seen_places.resize(counts)
            table.counts.resize(counts)

        # Adds what another table holds.
        def add_all(table: mutable CreditTable&, other: CreditTable&) -> void can[Memory.Allocate, Abort.Panic]:
            for at in 0..<other.shares.count |table|:
                add_share(table, other.places[at], other.ways[at], other.shares[at])
            for at in 0..<other.counts.count |table|:
                add_count(table, other.seen_places[at], other.counts[at])
