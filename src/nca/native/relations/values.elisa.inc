"""
Readings of values that Elisa holds itself: truth values, whole and real numbers, and sets of whole numbers.

A table gives each value a number, which is that of its reading. The types count: whole 1, real 1.0 and true are three values,
and there is no step or order between values of two types. The table keeps every value it has met.
"""
include "std:collections.elisa"
include "./reading.elisa.inc"
include "./turning.elisa.inc"

@intrinsic("elisa.f64_to_bits")
extern reading_number_bits(value: f64) -> u64

@intrinsic("elisa.f64_from_bits")
extern reading_number_from_bits(bits: u64) -> f64

enum SlotValue:
    Truth(held: bool)
    Whole(number: i64)
    Real(number: f64)
    # A set of whole numbers.
    Members
    # What a bag reads, a set of readings.
    Bag

# Each value is a word: its type, and what it is, sets with their members in order.
struct ValueTable:
    words: mutable WordTable

module SlotValues:
    private:
        const TruthWord: i64 = 0
        const WholeWord: i64 = 1
        const RealWord: i64 = 2
        const MembersWord: i64 = 3
        const BagWord: i64 = 4
        const Largest: i64 = 9223372036854775807

        def ascending(left: i64, right: i64) -> bool:
            left < right

        def sorted(numbers: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            ordered: mutable darray[i64] = numbers.clone()
            sort[i64](ordered, ascending)
            ordered

        # A set: its type and its members, sorted and each once.
        def set_word(kind: i64, numbers: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for number in sorted(numbers) |word: darray[i64] = [kind]| -> word:
                word.push(number) if word.count == 1 or word[word.count - 1] != number

        # The numbers that a word has after its type.
        def rest[@storage](table: ValueTable& @storage, value: i64) -> view[i64] @storage can[Abort.Panic]:
            WordTables::entry(&table.words, value)[1:]

        def one(table: mutable ValueTable&, kind: i64, number: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            word: i64[2] = [kind, number]
            WordTables::intern(&table.words, word[:])

        # The second less the first, where it is a whole number that there is.
        def difference(first: i64, second: i64) -> i64 error[ProbeError]:
            raise ProbeError.TooLarge if first < 0 and second > Largest + first
            raise ProbeError.TooLarge if first > 0 and second < -Largest + first - 1
            second - first

        def sign(below: bool, above: bool) -> i64:
            1 if below else -1 if above else 0

        def has(members: view[i64], number: i64) -> bool:
            any member in members where member == number

        def both_sets(table: ValueTable&, first: i64, second: i64) -> void error[ProbeError] can[Abort.Panic]:
            raise ProbeError.Unlike if not (value(table, first) is SlotValue.Members) or not (value(table, second) is SlotValue.Members)

    public:
        # A table with the values that readings begin with: false, true, -1, 0 and 1.
        def empty() -> ValueTable can[Memory.Allocate, Abort.Panic]:
            table: mutable ValueTable = ValueTable{words: WordTables::empty()}
            _ = |table|
                _ = truth(&table, false)
                _ = truth(&table, true)
                for number in -1..<2 |table|:
                    _ = whole(&table, number)
            table

        def holds(table: ValueTable&, value: i64) -> bool:
            value >= 0 and value < WordTables::count(&table.words)

        def truth(table: mutable ValueTable&, held: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
            one(table, TruthWord, (1 if held else 0))

        def whole(table: mutable ValueTable&, number: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            one(table, WholeWord, number)

        # What is no number reads as nothing.
        def real(table: mutable ValueTable&, number: f64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return Reading::Nothing if number != number
            one(table, RealWord, reading_number_bits(0.0 if number == 0.0 else number).i64())

        def members(table: mutable ValueTable&, numbers: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            word: darray[i64] = set_word(MembersWord, numbers)
            WordTables::intern(&table.words, word[:])

        def bag(table: mutable ValueTable&, readings: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            word: darray[i64] = set_word(BagWord, readings)
            WordTables::intern(&table.words, word[:])

        def value(table: ValueTable&, number: i64) -> SlotValue can[Abort.Panic]:
            requires holds(table, number)
            word: view[i64] = WordTables::entry(&table.words, number)
            match word[0]:
                TruthWord: SlotValue.Truth(word[1] != 0)
                WholeWord: SlotValue.Whole(word[1])
                RealWord: SlotValue.Real(reading_number_from_bits(word[1].u64()))
                MembersWord: SlotValue.Members
                _: SlotValue.Bag

        # The members of a set, or the numbers of the readings in a bag, the smallest first.
        def members_of[@storage](table: ValueTable& @storage, number: i64) -> view[i64] @storage can[Abort.Panic]:
            requires holds(table, number)
            rest(table, number)

        def step(table: mutable ValueTable&, first: i64, second: i64) -> i64 error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            if (value(table, first) is SlotValue.Whole(from_number)) and (value(table, second) is SlotValue.Whole(to_number)):
                return whole(table, try difference(from_number, to_number))
            if (value(table, first) is SlotValue.Real(from_number)) and (value(table, second) is SlotValue.Real(to_number)):
                return real(table, to_number - from_number)
            raise ProbeError.Unlike

        def order(table: ValueTable&, first: i64, second: i64) -> i64 error[ProbeError] can[Abort.Panic]:
            if (value(table, first) is SlotValue.Whole(left)) and (value(table, second) is SlotValue.Whole(right)):
                return sign(left < right, left > right)
            if (value(table, first) is SlotValue.Real(left)) and (value(table, second) is SlotValue.Real(right)):
                return sign(left < right, left > right)
            raise ProbeError.Unlike

        def meld(table: mutable ValueTable&, how: Melding, first: i64, second: i64) -> i64 error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            try both_sets(table, first, second)
            taken: darray[i64] =
                one_set: view[i64] = rest(table, first)
                other: view[i64] = rest(table, second)
                from_first: darray[i64] = [member for member in one_set if (how.both if has(other, member) else how.first_alone)]
                for member in other |taken: darray[i64] = from_first| -> taken:
                    taken.push(member) if how.second_alone and not has(one_set, member)
            members(table, taken[:])

        def turn(table: mutable ValueTable&, ring: i64, first: i64, second: i64) -> i64 error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            try both_sets(table, first, second)
            turns: darray[i64] = Turning::turns(ring, rest(table, first), rest(table, second))
            members(table, turns[:])

        def share(table: ValueTable&, first: i64, second: i64) -> bool error[ProbeError] can[Abort.Panic]:
            try both_sets(table, first, second)
            other: view[i64] = rest(table, second)
            any member in rest(table, first) where has(other, member)

        def count(table: mutable ValueTable&, held: i64) -> i64 error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            match value(table, held):
                SlotValue.Members: whole(table, rest(table, held).len.i64())
                SlotValue.Bag: whole(table, rest(table, held).len.i64())
                _: raise ProbeError.Unlike

# What readings of an observation come to, which `seen` has the values of by their slots, below 0 for nothing. A call that a
# value has no answer for ends the reading, and `trouble` has why.
module ValueReadings:
    public:
        def value(table: ValueTable&, seen: view[i64], slot: i64) -> i64 error[ProbeError] can[Abort.Panic]:
            raise ProbeError.Unplaced if slot < 0 or slot >= seen.len.i64()
            return Reading::Nothing if seen[slot] < 0
            raise ProbeError.Malformed if not SlotValues::holds(table, seen[slot])
            seen[slot]

        # Keeps why a reading ends, and says that it does.
        def ended(reason: ProbeError, trouble: mutable ProbeError&) -> i64:
            trouble <- reason
            Reading::Nothing - 1

handler static HeldValues(table: mutable ValueTable&, seen: view[i64], trouble: mutable ProbeError&) for ReadingCaller:
    def value(slot: i64) -> i64:
        catch ValueReadings::value(table, seen, slot):
            reading: reading
            error reason: ValueReadings::ended(reason, trouble)

    def step(first: i64, second: i64) -> i64:
        catch SlotValues::step(table, first, second):
            reading: reading
            error reason: ValueReadings::ended(reason, trouble)

    def meld(how: Melding, first: i64, second: i64) -> i64:
        catch SlotValues::meld(table, how, first, second):
            reading: reading
            error reason: ValueReadings::ended(reason, trouble)

    def turn(ring: i64, first: i64, second: i64) -> i64:
        catch SlotValues::turn(table, ring, first, second):
            reading: reading
            error reason: ValueReadings::ended(reason, trouble)

    def count(held: i64) -> i64:
        catch SlotValues::count(table, held):
            reading: reading
            error reason: ValueReadings::ended(reason, trouble)

    def bag(held: view[i64]) -> i64:
        SlotValues::bag(table, held)

    def same(first: i64, second: i64) -> i64:
        1 if first == second else 0

    def share(first: i64, second: i64) -> i64:
        catch SlotValues::share(table, first, second):
            shared: 1 if shared else 0
            error reason: ValueReadings::ended(reason, trouble)

    def order(first: i64, second: i64) -> i64:
        catch SlotValues::order(table, first, second):
            sign: sign
            error reason: ValueReadings::ended(reason, trouble)

module ReadingValues:
    private:
        # Why a reading ended, by what its caller says of it.
        def because(reason: ProbeError, trouble: ProbeError) -> ProbeError:
            trouble if reason == ProbeError.Stopped else reason

        def read(book: ProbeBook&, probes: view[i64], table: mutable ValueTable&, seen: view[i64], trouble: mutable ProbeError&) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            can ReadingCaller with HeldValues(table, seen, trouble):
                return try Reading::of(book, probes)

        def kept_by(book: ProbeBook&, lines: ReadLines&, table: mutable ValueTable&, seen: view[i64], trouble: mutable ProbeError&) -> KeptReadings error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            can ReadingCaller with HeldValues(table, seen, trouble):
                return try Reading::kept(book, lines)

    public:
        # What some probes read, by the numbers of the values in the table.
        def of(book: ProbeBook&, probes: view[i64], table: mutable ValueTable&, seen: view[i64]) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            trouble: mutable ProbeError = ProbeError.Stopped
            catch read(book, probes, table, seen, &trouble):
                readings: readings
                error reason: raise because(reason, trouble)

        # What the last of some lines keeps.
        def kept(book: ProbeBook&, lines: ReadLines&, table: mutable ValueTable&, seen: view[i64]) -> KeptReadings error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            trouble: mutable ProbeError = ProbeError.Stopped
            catch kept_by(book, lines, table, seen, &trouble):
                counts: counts
                error reason: raise because(reason, trouble)
