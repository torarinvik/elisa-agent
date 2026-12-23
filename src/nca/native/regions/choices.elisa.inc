"""
Choosing one entry of each of several families, the best choices first (THEORY §36.31).

A choice is better if its entries serve more cases together, then if they cost less, then if its places come first. Each
family is in that order itself.
"""
include "../planner/rows.elisa.inc"
include "../credit/sums.elisa.inc"

struct FamilyEntry:
    served: i64
    cost: f64

struct Families:
    entries: mutable darray[FamilyEntry]
    # Where the entries of each family end.
    ends: mutable darray[i64]

struct RankedChoice:
    served: i64
    cost: f64
    # Its row of places.
    row: i64

struct ChoiceSearch:
    # A place in each family for each choice met.
    places: mutable NumberRows
    # The choices met by the hash of their places.
    met: mutable ChainTable
    # Those not given yet, as a heap.
    waiting: mutable darray[RankedChoice]

module Choices:
    private:
        const Mixer: u64 = 0x9e3779b97f4a7c15

        def start(families: Families&, family: usize) -> i64 can[Abort.Panic]:
            families.ends[family - 1] if family > 0 else 0

        def before(places: NumberRows&, left: RankedChoice, right: RankedChoice) -> bool can[Abort.Panic]:
            return left.served > right.served if left.served != right.served
            return left.cost < right.cost if left.cost != right.cost
            for axis in 0..<Rows::size(places, left.row):
                first: i64 = Rows::at(places, left.row, axis)
                second: i64 = Rows::at(places, right.row, axis)
                return first < second if first != second
            false

        def hash(places: view[i64]) -> i64:
            for place in places |mixed: u64 = 1| -> (mixed >> 1).i64():
                mixed <- (mixed ^ place.u64()) * Mixer
                mixed <- mixed ^ (mixed >> 29)

        def was_met(search: ChoiceSearch&, places: view[i64], number: i64) -> bool can[Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(&search.met, number)| -> false:
                return true if not (any axis in 0..<places.len where Rows::at(&search.places, search.met.items[cell], axis.i64()) != places[axis])
                cell <- search.met.next[cell]

        def ranked(families: Families&, places: view[i64], row: i64) -> RankedChoice can[Memory.Allocate, Abort.Panic]:
            chosen: darray[FamilyEntry] = [families.entries[start(families, axis) + place] for axis, place in places.enumerate()]
            costs: darray[f64] = [entry.cost for entry in chosen]
            RankedChoice{served: (sum + entry.served for entry in chosen with sum: i64 = 0), cost: Sums::compensated(costs[:]), row: row}

        def exchange(search: mutable ChoiceSearch&, left: usize, right: usize) -> void can[Abort.Panic]:
            held: RankedChoice = search.waiting[left]
            search.waiting[left] <- search.waiting[right]
            search.waiting[right] <- held

        def rise(search: mutable ChoiceSearch&) -> void can[Abort.Panic]:
            while at > 0 and before(&search.places, search.waiting[at], search.waiting[(at - 1) / 2]) |search, at: usize = search.waiting.count - 1|:
                exchange(search, at, (at - 1) / 2)
                at <- (at - 1) / 2

        # The better of the two below a place.
        def below(search: ChoiceSearch&, at: usize) -> usize can[Abort.Panic]:
            left: usize = 2 * at + 1
            left + 1 if left + 1 < search.waiting.count and before(&search.places, search.waiting[left + 1], search.waiting[left]) else left

        def sink(search: mutable ChoiceSearch&) -> void can[Abort.Panic]:
            while 2 * at + 1 < search.waiting.count |search, at: usize = 0|:
                child: usize = below(search, at)
                break if not before(&search.places, search.waiting[child], search.waiting[at])
                exchange(search, at, child)
                at <- child

        # Lets a choice wait that was not met.
        def meet(search: mutable ChoiceSearch&, families: Families&, places: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            _ = |search|
                number: i64 = hash(places)
                return if was_met(search, places, number)
                Chains::add(&search.met, number, search.places.ends.count.i64())
            search.waiting.push(ranked(families, places, search.places.ends.count.i64()))
            Rows::add(&search.places, places)
            rise(search)

        def nothing() -> ChoiceSearch can[Memory.Allocate]:
            ChoiceSearch{places: Rows::empty(), met: Chains::empty(), waiting: []}

        # Lets the first of every family wait.
        def started(search: mutable ChoiceSearch, families: Families&) -> ChoiceSearch can[Memory.Allocate, Abort.Panic]:
            _ = |search|
                first: darray[i64] = [0 for _ in families.ends]
                meet(&search, families, first[:])
            search

        # Takes the best choice off the heap.
        def taken(search: mutable ChoiceSearch&) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = search.waiting[0].row
            search.waiting[0] <- search.waiting[search.waiting.count - 1]
            search.waiting.resize(search.waiting.count - 1)
            sink(search)
            row

    public:
        def begun(families: Families&) -> ChoiceSearch can[Memory.Allocate, Abort.Panic]:
            return nothing() if families.ends.count == 0 or (any family in 0..<families.ends.count where start(families, family) == families.ends[family])
            started(nothing(), families)

        # The places of the next choice, or none.
        def next(search: mutable ChoiceSearch&, families: Families&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if search.waiting.count == 0
            places: mutable darray[i64] = Rows::row(&search.places, taken(search)).clone()
            for axis in 0..<places.count |search, places| -> places:
                continue if start(families, axis) + places[axis] + 1 >= families.ends[axis]
                places[axis] <- places[axis] + 1
                meet(search, families, places[:])
                places[axis] <- places[axis] - 1
