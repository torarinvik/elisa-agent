"""
The C interface of probes, which read how the values at the slots of an observation stand to one another (THEORY §55, §59, §60,
`relations/`).

A book numbers probes from 0 on, equal ones alike. One is written as its kind, a number that goes with it, and the probes
that it is made of; `probes_add` gives its number, and `probes_word` writes it again. The kinds are

    0 value     1 same     2 order     3 step     4 meld     5 turn     6 share     7 count     8 bag

and the number is the slot of a value, the places of a turn's ring, for a meld the sum of 1 for the members of the second set
alone, 2 for those of the first alone and 4 for those of both, and otherwise 0.

These compose probes, and write their numbers into `found` and how many there are into `count`; status 87 says that there is
no room for them, and the call may be made again:

    probes_pool         the samenesses in groups of slots that end at `ends`, then the orders in those that are `ordered`
    probes_analogies    pairs of slots that stand alike and take the same step or, where `ring` is not below 0, are turned
                        alike on it. Slot s stands at the `width` numbers from s * width on of `places`, where `readings`
                        has a probe that is read there, or the slot's value where there are no readings.
    probes_lines        a reading of each line of 3 slots: 0 for sums, 1 for excesses, 2 for melds
    probes_told         what a line of slots could keep, which hold sets where `sets` is not 0; `count` has the sizes of
                        the 3 groups
    probes_agreeing     whether each two probes of a group read the same
    probes_lifted       the analogies between the steps of some probes at every place where all their slots stand
    probes_moved        some probes at the slots that moves take them to: rows of where each of `slots` slots goes, or -1
    probes_found        the relations that judgements pay for: `numbers` has a row for each judgement with the number at
                        each of `slots`, NaN for none

A table of values numbers these, false, true, -1, 0 and 1 being 0 to 4, and keeps all that it has met. A value is a truth value,
a whole number, a real one, a set of whole numbers or, from a bag, a set of values: `values_read` gives this as 0 to 4 in `kind`,
the truth value or the whole number in `whole`, the real one in `real`, and how many members a set has in `whole`. The types count: whole 1 and real 1.0 are
not the same, and have no step and no order.

`probes_read` writes what probes read of an observation, whose slot s has the value `seen[s]` or nothing where this is below 0.
`lines_open` holds what there is to read of `lines` lines of one length, and `lines_kept` writes how many of those readings the
lines before the last agree on and the last keeps, for the 3 groups of `probes_told`.

`probes_ask` and `lines_ask` read an observation that the caller has, whose readings have numbers that the caller gives them, 0
to 4 as in a table:

    int64_t ask(uintptr_t context, int64_t kind, int64_t number, const int64_t *readings, size_t count)

answers what a probe of this kind with this number reads of those readings: the number of a reading, or -1 for nothing. For a
sameness and a share it is 1 or 0, for an order 1 where the second is the greater, 0, or -1. An answer below -1, or below 0 for a sameness or a share, ends the call with status 202.
"""
include "../handles.elisa.inc"
include "../../public/relations/probe_moving.elisa"
include "../../public/relations/relation_finding.elisa"
include "../../public/relations/probe_values.elisa"

# The values that a host's observations have. It is passed whole, so that what its table grows by is its own.
struct KeptValues:
    memory: owned region
    table: mutable ValueTable @memory

# What a host has to read of lines.
struct HeldLines:
    memory: owned region
    read: ReadLines @memory

# A value as a host reads it.
struct ShownValue:
    kind: i64
    whole: i64
    real: f64

struct ElisaAgentFindingRule layout(c):
    margin: f64
    most: i64
    deep: u32

module ProbeInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Unplaced: i32 = 220
        const Unlike: i32 = 221
        const TooLarge: i32 = 222

        # What the caller's function says of some readings, or of a slot.
        def asked(entry: void&, context: uintptr, what: i64, detail: i64, readings: view[i64]) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            nothing: i64 = 0
            first: i64& = &readings[0] if readings.len > 0 else &nothing
            entry.call_as[fn(uintptr, i64, i64, i64&, usize) -> i64](context, what, detail, first, readings.len)

        # -1 is nothing, and less ends the reading.
        def reading_of(answer: i64) -> i64? error[ProbeError]:
            raise ProbeError.Stopped if answer < Reading::Nothing
            return null if answer == Reading::Nothing
            answer

        def truth_of(answer: i64) -> bool error[ProbeError]:
            raise ProbeError.Stopped if answer < 0
            answer != 0

        handler static CalledReadings(entry: void&, context: uintptr) for SlotReadings:
            def value(slot: i64) -> i64? error[ProbeError]:
                nothing: i64[1] = [0]
                try reading_of(asked(entry, context, 0, slot, nothing[:0]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def same(first: i64, second: i64) -> bool error[ProbeError]:
                readings: i64[2] = [first, second]
                try truth_of(asked(entry, context, 1, 0, readings[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def order(first: i64, second: i64) -> i64 error[ProbeError]:
                sign: i64 =
                    readings: i64[2] = [first, second]
                    asked(entry, context, 2, 0, readings[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                raise ProbeError.Stopped if sign < -1
                sign

            def step(first: i64, second: i64) -> i64? error[ProbeError]:
                readings: i64[2] = [first, second]
                try reading_of(asked(entry, context, 3, 0, readings[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def meld(how: Melding, first: i64, second: i64) -> i64? error[ProbeError]:
                readings: i64[2] = [first, second]
                try reading_of(asked(entry, context, 4, Probes::taking(how), readings[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def turn(ring: i64, first: i64, second: i64) -> i64? error[ProbeError]:
                readings: i64[2] = [first, second]
                try reading_of(asked(entry, context, 5, ring, readings[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def share(first: i64, second: i64) -> bool error[ProbeError]:
                readings: i64[2] = [first, second]
                try truth_of(asked(entry, context, 6, 0, readings[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def count(held: i64) -> i64? error[ProbeError]:
                readings: i64[1] = [held]
                try reading_of(asked(entry, context, 7, 0, readings[:]) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

            def bag(held: view[i64]) -> i64? error[ProbeError]:
                try reading_of(asked(entry, context, 8, 0, held) can[Unsafe.PointerCast, Unsafe.PointerArithmetic])

        def status(reason: ProbeError) -> i32:
            match reason:
                ProbeError.Malformed: Malformed
                ProbeError.Unplaced: Unplaced
                ProbeError.Unlike: Unlike
                ProbeError.TooLarge: TooLarge
                ProbeError.Stopped: Stopped

        def book_at(book: uintptr) -> mutable ProbeBook& can[Unsafe.PointerCast]:
            Handles::at[ProbeBook](book)

        def table_at(table: uintptr) -> mutable KeptValues& can[Unsafe.PointerCast]:
            Handles::at[KeptValues](table)

        def empty_table() -> KeptValues can[Memory.Allocate, Abort.Panic]:
            region memory(1024)
            KeptValues{memory: move memory, table: SlotValues::empty()}

        def whole_put(kept: mutable KeptValues&, number: i64, value: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            number_put(SlotValues::whole(&kept.table, number), value)

        def real_put(kept: mutable KeptValues&, number: f64, value: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            number_put(SlotValues::real(&kept.table, number), value)

        def members_put(kept: mutable KeptValues&, numbers: view[i64], value: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            number_put(SlotValues::members(&kept.table, numbers), value)

        def read_seen(book: ProbeBook&, probes: view[i64], kept: mutable KeptValues&, seen: view[i64], readings: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            catch ReadingValues::of(book, probes, &kept.table, seen):
                read: copied(read[:], readings)
                error reason: status(reason)

        def count_kept(book: ProbeBook&, lines: ReadLines&, kept: mutable KeptValues&, seen: view[i64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            catch ReadingValues::kept(book, lines, &kept.table, seen):
                readings: write_kept(readings, counts)
                error reason: status(reason)

        def copied(numbers: view[i64], output: mutable view[i64]) -> i32 can[Abort.Panic]:
            output[0:numbers.len] <- numbers
            Success

        def write(numbers: view[i64], output: mutable view[i64], count: mutable view[i64]) -> i32 can[Abort.Panic]:
            count[0] <- numbers.len.i64()
            return Small if numbers.len > output.len
            copied(numbers, output)

        def negative(numbers: view[i64]) -> bool:
            any number in numbers where number < 0

        def pooled(book: uintptr, slots: view[i64], ends: view[i64], ordered: view[u8]) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise ProbeError.Malformed if negative(slots)
            flags: darray[bool] = [flag != 0 for flag in ordered]
            try ProbeComposing::pool(book_at(book), NumberGroups{numbers: slots, ends: ends}, flags[:])

        def analogous(book: uintptr, places: SlotPlaces, readings: view[i64], ring: i64) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise ProbeError.Malformed if places.width == 0
            pairs: PairReading = PairReading.Turn(ring) if ring >= 0 else PairReading.Step
            return try ProbeComposing::analogies(book_at(book), places, readings, pairs) if readings.len > 0
            values: darray[i64] = ProbeComposing::slot_values(book_at(book), (places.numbers.len / places.width).i64())
            try ProbeComposing::analogies(book_at(book), places, values[:], pairs)

        def read_lines(book: uintptr, slots: view[i64], reading: i64) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise ProbeError.Malformed if negative(slots)
            try ProbeComposing::lines(book_at(book), slots, (get LineReading.from_value(reading) else raise ProbeError.Malformed))

        def agreed(book: uintptr, probes: view[i64], ends: view[i64]) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try ProbeComposing::agreeing(book_at(book), NumberGroups{numbers: probes, ends: ends})

        # The probes of the three groups one after another, and how many each has.
        def write_groups(read: LineReadings&, found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            every: mutable darray[i64] = read.fixing.clone()
            _ = |every|
                every.extend(read.counting[:])
                every.extend(read.loose[:])
            sizes: i64[3] = [read.fixing.count.i64(), read.counting.count.i64(), read.loose.count.i64()]
            _ = copied(sizes[:], count)
            Small if every.count > found.len else copied(every[:], found)

        def held_lines(read: ReadLines&) -> HeldLines can[Memory.Allocate]:
            region memory(1024)
            HeldLines{memory: move memory, read: ReadLines{probes: read.probes.clone(), lines: read.lines, size: read.size, fixing: read.fixing, counting: read.counting}}

        def asked_probes(book: uintptr, probes: view[i64], ask: void&, context: uintptr) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can SlotReadings with CalledReadings(ask, context):
                return try Reading::of(book_at(book), probes)

        def asked_lines(book: uintptr, lines: uintptr, ask: void&, context: uintptr) -> KeptReadings error[ProbeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can SlotReadings with CalledReadings(ask, context):
                return try Reading::kept(book_at(book), &Handles::at[HeldLines](lines).read)

        def write_kept(kept: KeptReadings, counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            numbers: i64[3] = [kept.fixing, kept.counting, kept.loose]
            copied(numbers[:], counts)

        def shown_value(table: ValueTable&, value: i64) -> ShownValue can[Abort.Panic]:
            match SlotValues::value(table, value):
                SlotValue.Truth(held): ShownValue{kind: 0, whole: 1 if held else 0, real: 0.0}
                SlotValue.Whole(number): ShownValue{kind: 1, whole: number, real: 0.0}
                SlotValue.Real(number): ShownValue{kind: 2, whole: 0, real: number}
                SlotValue.Members: ShownValue{kind: 3, whole: SlotValues::members_of(table, value).len.i64(), real: 0.0}
                SlotValue.Bag: ShownValue{kind: 4, whole: SlotValues::members_of(table, value).len.i64(), real: 0.0}

        def number_put(number: i64, value: mutable view[i64]) -> i32 can[Abort.Panic]:
            value[0] <- number
            Success

    public:
        def open(book: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book.len != 1
            Handles::settled[ProbeBook](Probes::empty(), book)

        def close(book: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[ProbeBook](book)

        def add(book: uintptr, word: view[i64], probe: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or probe.len != 1
            catch Probes::added(book_at(book), word):
                number: number_put(number, probe)
                error reason: status(reason)

        def word(book: uintptr, probe: i64, word: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            return Malformed if not Probes::holds(book_at(book), probe)
            write(Probes::word(book_at(book), probe), word, count)

        def pool(book: uintptr, slots: view[i64], ends: view[i64], ordered: view[u8], found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            catch pooled(book, slots, ends, ordered):
                probes: write(probes[:], found, count)
                error reason: status(reason)

        def analogies(book: uintptr, places: view[i64], width: usize, readings: view[i64], ring: i64, found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            catch analogous(book, SlotPlaces{width: width, numbers: places}, readings, ring):
                probes: write(probes[:], found, count)
                error reason: status(reason)

        def lines(book: uintptr, slots: view[i64], reading: i64, found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            catch read_lines(book, slots, reading):
                probes: write(probes[:], found, count)
                error reason: status(reason)

        def told(book: uintptr, slots: view[i64], sets: u32, ring: i64, found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 3
            return Malformed if negative(slots)
            catch ProbeComposing::told(book_at(book), slots, sets != 0, ring):
                read: write_groups(&read, found, count)
                error reason: status(reason)

        def agreeing(book: uintptr, probes: view[i64], ends: view[i64], found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            catch agreed(book, probes, ends):
                made: write(made[:], found, count)
                error reason: status(reason)

        def lifted(book: uintptr, probes: view[i64], places: view[i64], width: usize, found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            catch ProbeComposing::lifted(book_at(book), probes, SlotPlaces{width: width, numbers: places}):
                made: write(made[:], found, count)
                error reason: status(reason)

        def moved(book: uintptr, probes: view[i64], moves: view[i64], slots: usize, found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            catch ProbeComposing::moved(book_at(book), probes, moves, slots):
                made: write(made[:], found, count)
                error reason: status(reason)

        def found(book: uintptr, slots: view[i64], numbers: view[f64], good: view[u8], rule: ElisaAgentFindingRule&, found: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or count.len != 1
            return Malformed if negative(slots)
            catch Finding::relations(book_at(book), JudgedSituations{slots: slots, numbers: numbers, good: good}, FindingRule{margin: rule.margin, most: rule.most, deep: rule.deep != 0}):
                probes: write(probes[:], found, count)
                error reason: status(reason)

        def open_values(table: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if table.len != 1
            Handles::settled[KeptValues](empty_table(), table)

        def close_values(table: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[KeptValues](table)

        def whole(table: uintptr, number: i64, value: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if table == 0 or value.len != 1
            whole_put(table_at(table), number, value)

        def real(table: uintptr, number: f64, value: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if table == 0 or value.len != 1
            real_put(table_at(table), number, value)

        def members(table: uintptr, numbers: view[i64], value: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if table == 0 or value.len != 1
            members_put(table_at(table), numbers, value)

        def read_value(table: uintptr, value: i64, kind: mutable view[i64], whole: mutable view[i64], real: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if table == 0 or kind.len != 1 or whole.len != 1 or real.len != 1
            return Malformed if not SlotValues::holds(&table_at(table).table, value)
            shown: ShownValue = shown_value(&table_at(table).table, value)
            kind[0] <- shown.kind
            whole[0] <- shown.whole
            real[0] <- shown.real
            Success

        def read_members(table: uintptr, value: i64, numbers: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if table == 0 or count.len != 1
            return Malformed if not SlotValues::holds(&table_at(table).table, value)
            match SlotValues::value(&table_at(table).table, value):
                SlotValue.Members: write(SlotValues::members_of(&table_at(table).table, value), numbers, count)
                SlotValue.Bag: write(SlotValues::members_of(&table_at(table).table, value), numbers, count)
                _: Unlike

        def read(book: uintptr, probes: view[i64], table: uintptr, seen: view[i64], readings: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or table == 0 or readings.len != probes.len
            read_seen(book_at(book), probes, table_at(table), seen, readings)

        def ask(book: uintptr, probes: view[i64], ask: uintptr, context: uintptr, readings: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or ask == 0 or readings.len != probes.len
            catch asked_probes(book, probes, (ask.cast[void&] can Unsafe.PointerCast), context):
                read: copied(read[:], readings)
                error reason: status(reason)

        def open_lines(book: uintptr, slots: view[i64], lines: usize, sets: u32, ring: i64, held: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or held.len != 1
            return Malformed if negative(slots)
            catch Reading::lines_of(book_at(book), slots, lines, sets != 0, ring):
                read: Handles::settled[HeldLines](held_lines(&read), held)
                error reason: status(reason)

        def close_lines(lines: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[HeldLines](lines)

        def kept(book: uintptr, lines: uintptr, table: uintptr, seen: view[i64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or lines == 0 or table == 0 or counts.len != 3
            count_kept(book_at(book), &Handles::at[HeldLines](lines).read, table_at(table), seen, counts)

        def kept_asking(book: uintptr, lines: uintptr, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if book == 0 or lines == 0 or ask == 0 or counts.len != 3
            catch asked_lines(book, lines, (ask.cast[void&] can Unsafe.PointerCast), context):
                kept: write_kept(kept, counts)
                error reason: status(reason)

export fn elisa_agent_probes_open(book: mutable view[uintptr]) -> i32 = ProbeInterface::open
export fn elisa_agent_probes_close(book: uintptr) -> void = ProbeInterface::close
export fn elisa_agent_probes_add(book: uintptr, word: view[i64], probe: mutable view[i64]) -> i32 = ProbeInterface::add
export fn elisa_agent_probes_word(book: uintptr, probe: i64, word: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::word
export fn elisa_agent_probes_pool(book: uintptr, slots: view[i64], ends: view[i64], ordered: view[u8], found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::pool
export fn elisa_agent_probes_analogies(book: uintptr, places: view[i64], width: usize, readings: view[i64], ring: i64, found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::analogies
export fn elisa_agent_probes_lines(book: uintptr, slots: view[i64], reading: i64, found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::lines
export fn elisa_agent_probes_told(book: uintptr, slots: view[i64], sets: u32, ring: i64, found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::told
export fn elisa_agent_probes_agreeing(book: uintptr, probes: view[i64], ends: view[i64], found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::agreeing
export fn elisa_agent_probes_lifted(book: uintptr, probes: view[i64], places: view[i64], width: usize, found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::lifted
export fn elisa_agent_probes_moved(book: uintptr, probes: view[i64], moves: view[i64], slots: usize, found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::moved
export fn elisa_agent_probes_found(book: uintptr, slots: view[i64], numbers: view[f64], good: view[u8], rule: ElisaAgentFindingRule&, found: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::found
export fn elisa_agent_values_open(table: mutable view[uintptr]) -> i32 = ProbeInterface::open_values
export fn elisa_agent_values_close(table: uintptr) -> void = ProbeInterface::close_values
export fn elisa_agent_values_whole(table: uintptr, number: i64, value: mutable view[i64]) -> i32 = ProbeInterface::whole
export fn elisa_agent_values_real(table: uintptr, number: f64, value: mutable view[i64]) -> i32 = ProbeInterface::real
export fn elisa_agent_values_members(table: uintptr, numbers: view[i64], value: mutable view[i64]) -> i32 = ProbeInterface::members
export fn elisa_agent_values_read(table: uintptr, value: i64, kind: mutable view[i64], whole: mutable view[i64], real: mutable view[f64]) -> i32 = ProbeInterface::read_value
export fn elisa_agent_values_read_members(table: uintptr, value: i64, numbers: mutable view[i64], count: mutable view[i64]) -> i32 = ProbeInterface::read_members
export fn elisa_agent_probes_read(book: uintptr, probes: view[i64], table: uintptr, seen: view[i64], readings: mutable view[i64]) -> i32 = ProbeInterface::read
export fn elisa_agent_probes_ask(book: uintptr, probes: view[i64], ask: uintptr, context: uintptr, readings: mutable view[i64]) -> i32 = ProbeInterface::ask
export fn elisa_agent_lines_open(book: uintptr, slots: view[i64], lines: usize, sets: u32, ring: i64, held: mutable view[uintptr]) -> i32 = ProbeInterface::open_lines
export fn elisa_agent_lines_close(lines: uintptr) -> void = ProbeInterface::close_lines
export fn elisa_agent_lines_kept(book: uintptr, lines: uintptr, table: uintptr, seen: view[i64], counts: mutable view[i64]) -> i32 = ProbeInterface::kept
export fn elisa_agent_lines_ask(book: uintptr, lines: uintptr, ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 = ProbeInterface::kept_asking
