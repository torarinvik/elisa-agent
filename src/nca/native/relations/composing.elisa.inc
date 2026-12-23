"""
Probes composed over slots (THEORY §55, §59, §60): every sameness and order within a kind, relations between pairs of slots that
stand alike, readings of lines of slots, and probes moved to other slots. Each answers with the numbers of probes in a book.
"""
include "./probes.elisa.inc"

# Where slots stand: slot s at the `width` numbers from s * width on.
struct SlotPlaces:
    width: usize
    numbers: view[i64]

# What is read of a line of three slots.
enum LineReading:
    # Whether the step between its ends is the value between them, either way.
    Sums
    # What that step holds beyond the value, either way.
    Excesses
    # Whether the last set is made of the first two, in each way that turns on both.
    Melds

# What of a pair of slots is the same, or shared, where pairs stand alike.
enum PairReading:
    Step
    # The turns of a ring of so many places.
    Turn(ring: i64)

# What is read of a line of slots, by how far a reading fixes the last slot (60.4): what one value of it alone keeps, what
# fixes how many members it has and not which, and what does not turn on it.
struct LineReadings:
    fixing: darray[i64]
    counting: darray[i64]
    loose: darray[i64]

module ProbeComposing:
    public:
        const Melds: i64 = 5

        # The ways a set is made of two that turn on both.
        def melding(way: i64) -> Melding:
            match way:
                0: Melding{second_alone: true, first_alone: true, both: true}
                1: Melding{second_alone: false, first_alone: false, both: true}
                2: Melding{second_alone: true, first_alone: true, both: false}
                3: Melding{second_alone: false, first_alone: true, both: false}
                _: Melding{second_alone: true, first_alone: false, both: false}

    private:
        const Furthest: i64 = 2305843009213693952

        def values(book: mutable ProbeBook&, slots: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for slot in slots |book, found: darray[i64] = []| -> found:
                found.push(Probes::value(book, slot))

        # Adds whether each two of some probes read the same.
        def add_samenesses(book: mutable ProbeBook&, held: view[i64], found: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            for one in 0..<held.len |book, found|:
                for other in one + 1..<held.len |book, found|:
                    found.push(Probes::same(book, held[one], held[other]))

        def add_orders(book: mutable ProbeBook&, held: view[i64], found: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            for one in 0..<held.len |book, found|:
                for other in one + 1..<held.len |book, found|:
                    found.push(Probes::order(book, held[one], held[other]))

        # The steps from each probe to the next.
        def steps(book: mutable ProbeBook&, held: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for at in 1..<held.len |book, found: darray[i64] = []| -> found:
                found.push(Probes::step(book, held[at - 1], held[at]))

        # What the step between the ends of three readings holds beyond the one between, from one end or from the other.
        def excess(book: mutable ProbeBook&, near: i64, between: i64, far: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            across: i64 = Probes::step(book, near, far)
            Probes::step(book, between, across)

        def sum(book: mutable ProbeBook&, near: i64, between: i64, far: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            across: i64 = Probes::step(book, near, far)
            Probes::same(book, across, between)

        def add_melds(book: mutable ProbeBook&, line: view[i64], found: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            for way in 0..<Melds |book, found|:
                made: i64 = Probes::meld(book, melding(way), line[0], line[1])
                found.push(Probes::same(book, made, line[2]))

        def add_line(book: mutable ProbeBook&, line: view[i64], reading: LineReading, found: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            match reading:
                LineReading.Sums:
                    found.push(sum(book, line[0], line[1], line[2]))
                    found.push(sum(book, line[2], line[1], line[0]))
                LineReading.Excesses:
                    found.push(excess(book, line[0], line[1], line[2]))
                    found.push(excess(book, line[2], line[1], line[0]))
                LineReading.Melds: add_melds(book, line, found)

        def extend_but_last(found: mutable darray[i64]&, probes: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            found.extend(probes[:probes.len - 1]) if probes.len > 0

        # The readings of a line of numbers that fix its last, and those that do not.
        def numbers(book: mutable ProbeBook&, held: view[i64]) -> (fixing: darray[i64], loose: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            requires held.len > 1
            between: darray[i64] = steps(book, held)
            bends: darray[i64] = steps(book, between[:])
            fixing: mutable darray[i64] = [between[between.count - 1]]
            loose: mutable darray[i64] = []
            _ = |book, fixing, loose|
                fixing.push(bends[bends.count - 1]) if bends.count > 0
                add_line(book, held, LineReading.Excesses, &fixing) if held.len == 3
                add_samenesses(book, held, &loose)
                extend_but_last(&loose, between[:])
                extend_but_last(&loose, bends[:])
                loose.push(Probes::bag(book, held))
            (fixing, loose)

        # The turns that carry each set of a line onto the next, and whether each two of these share one.
        def shared_turns(book: mutable ProbeBook&, held: view[i64], ring: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            turned: darray[i64] =
                for at in 1..<held.len |book, turned: darray[i64] = []| -> turned:
                    turned.push(Probes::turn(book, ring, held[at - 1], held[at])) if ring != 0
            for at in 1..<turned.count |book, shared: darray[i64] = []| -> shared:
                shared.push(Probes::share(book, turned[at - 1], turned[at]))

        def counts(book: mutable ProbeBook&, held: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for one in held |book, found: darray[i64] = []| -> found:
                found.push(Probes::count_of(book, one))

        def sets(book: mutable ProbeBook&, held: view[i64], ring: i64) -> LineReadings can[Memory.Allocate, Abort.Panic]:
            shared: darray[i64] = shared_turns(book, held, ring)
            sizes: darray[i64] = counts(book, held)
            many = numbers(book, sizes[:])
            fixing: mutable darray[i64] = []
            loose: mutable darray[i64] = []
            _ = |book, fixing, loose|
                add_melds(book, held, &fixing) if held.len == 3
                fixing.push(shared[shared.count - 1]) if shared.count > 0
                add_samenesses(book, held, &loose)
                loose.push(Probes::bag(book, held))
                extend_but_last(&loose, shared[:])
                loose.extend(many.loose[:])
            LineReadings{fixing: fixing, counting: many.fixing, loose: loose}

        # Writes how far and which way one slot stands from another, and says whether that is ahead: whether the first number
        # that is not 0 is above it.
        def ahead(places: SlotPlaces, first: i64, second: i64, apart: mutable darray[i64]&) -> bool can[Abort.Panic]:
            for at in 0..<places.width |apart|:
                apart[at] <- places.numbers[second.usize() * places.width + at] - places.numbers[first.usize() * places.width + at]
            for step in apart[:]:
                return step > 0 if step != 0
            false

        def read_pair(book: mutable ProbeBook&, reading: PairReading, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            match reading:
                PairReading.Step: Probes::step(book, first, second)
                PairReading.Turn(ring): Probes::turn(book, ring, first, second)

        # What is read of the pairs of some slots, those that stand alike under one number, in the order in which the pairs come.
        def alike(book: mutable ProbeBook&, places: SlotPlaces, slots: view[i64], readings: view[i64], reading: PairReading) -> ChainTable can[Memory.Allocate, Abort.Panic]:
            for first in 0..<slots.len |book, pairs: ChainTable = Chains::empty(), ways: WordTable = WordTables::empty(), apart: darray[i64] = [0 for _ in 0..<places.width]| -> pairs:
                for second in 0..<slots.len |book, pairs, ways, apart|:
                    if second != first and ahead(places, slots[first], slots[second], &apart):
                        Chains::add(&pairs, WordTables::intern(&ways, apart[:]), read_pair(book, reading, readings[first], readings[second]))

        def chained(pairs: ChainTable&, way: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(pairs, way), items: darray[i64] = []| -> items:
                items.push(pairs.items[cell])
                cell <- pairs.next[cell]

        def add_shares(book: mutable ProbeBook&, held: view[i64], found: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            for one in 0..<held.len |book, found|:
                for other in one + 1..<held.len |book, found|:
                    found.push(Probes::share(book, held[one], held[other]))

        def add_analogies(book: mutable ProbeBook&, places: SlotPlaces, slots: view[i64], readings: view[i64], reading: PairReading, found: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            pairs: ChainTable = alike(book, places, slots, readings, reading)
            while Chains::start(&pairs, way) >= 0 |book, found, way: i64 = 0|:
                held: darray[i64] = chained(&pairs, way)
                match reading:
                    PairReading.Step: add_samenesses(book, held[:], found)
                    PairReading.Turn(_): add_shares(book, held[:], found)
                way <- way + 1

        def placed(places: SlotPlaces) -> i64 error[ProbeError]:
            raise ProbeError.TooLarge if any number in places.numbers where number > Furthest or number < -Furthest
            return 0 if places.numbers.len == 0
            raise ProbeError.Malformed if places.width == 0 or places.numbers.len % places.width != 0
            (places.numbers.len / places.width).i64()

        # The probes of `found` from some place on that were not offered before.
        def add_new(offered: mutable NumberMap&, probes: view[i64], found: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            for probe in probes |offered, found|:
                if not NumberMaps::holds(offered, probe):
                    NumberMaps::put(offered, probe, 1)
                    found.push(probe)

    public:
        # Whether each two slots of a kind hold the same value, and then which holds the greater for the kinds that are ordered.
        def pool(book: mutable ProbeBook&, kinds: NumberRows&, ordered: view[bool]) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if ordered.len != kinds.ends.count
            found: mutable darray[i64] = []
            _ = |book, found|
                for kind in 0..<ordered.len.i64() |book, found|:
                    held: darray[i64] = values(book, Rows::row(kinds, kind))
                    add_samenesses(book, held[:], &found)
                for kind in 0..<ordered.len.i64() |book, found|:
                    if ordered[kind]:
                        held: darray[i64] = values(book, Rows::row(kinds, kind))
                        add_orders(book, held[:], &found)
            found

        # Whether two pairs of slots that stand alike take the same step, or are turned alike. Two pairs stand alike where the
        # second slot of each lies the same way and as far from the first. `readings` has the probe that is read at each slot.
        def analogies(book: mutable ProbeBook&, places: SlotPlaces, readings: view[i64], reading: PairReading) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if (try placed(places)) != readings.len.i64() or any probe in readings where not Probes::holds(book, probe)
            found: mutable darray[i64] = []
            _ = |book, found|
                slots: darray[i64] = [slot for slot in 0..<readings.len.i64()]
                add_analogies(book, places, slots[:], readings, reading, &found)
            found

        # The values at slots numbered from 0 on.
        def slot_values(book: mutable ProbeBook&, count: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for slot in 0..<count |book, found: darray[i64] = []| -> found:
                found.push(Probes::value(book, slot))

        # A reading of each line of three slots, one line after another.
        def lines(book: mutable ProbeBook&, slots: view[i64], reading: LineReading) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if slots.len % 3 != 0
            for line in 0..<slots.len / 3 |book, found: darray[i64] = []| -> found:
                held: darray[i64] = values(book, slots[3 * line:3 * line + 3])
                add_line(book, held[:], reading, &found)

        # Whether each two probes of a group read the same.
        def agreeing(book: mutable ProbeBook&, groups: NumberRows&) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if any probe in groups.values[:] where not Probes::holds(book, probe)
            for group in 0..<groups.ends.count.i64() |book, found: darray[i64] = []| -> found:
                add_samenesses(book, Rows::row(groups, group), &found)

        # What a rule along a line of slots could keep from line to line, where the slots hold numbers or, with `sets`, sets.
        # Sets of places may be turned on a ring of `ring` places, which is 0 for none.
        def told(book: mutable ProbeBook&, line: view[i64], sets: bool, ring: i64) -> LineReadings error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if line.len < 2
            held: darray[i64] = values(book, line)
            return ProbeComposing::sets(book, held[:], ring) if sets
            read = numbers(book, held[:])
            LineReadings{fixing: read.fixing, counting: [], loose: read.loose}
