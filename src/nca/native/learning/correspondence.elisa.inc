"""
Structures that are the same under a renaming of their parts (THEORY §58).

A structure is parts, each with a mark, and joins between two of them, which hold both ways. A part is described by
its mark and the descriptions of the parts it is joined to, round after round until no round tells more parts apart.
Parts are paired only with parts described alike, and the pairing is then sought part by part, each pair checked
against the joins of those before it.

Joins lie end to end, two parts to a join. Where a structure is read with doubts, each doubt has several ways, and
each way its joins; two structures may be the same when some reading of each is (§58.4).
"""
include "std:collections.elisa"
include "../planning_parts/word_table.elisa.inc"

error StructureError:
    # A join is not between two different parts, or the parts, ways or doubts are not laid out as said.
    Shape

# What a structure was given as: its marks and its joins.
struct GivenStructure:
    marks: view[i64]
    joins: view[i64]

# Ways to read a structure: the joins of all ways, where each way ends among them, and each doubt among the ways.
struct StructureDoubts:
    joins: view[i64]
    ways: view[i64]
    doubts: view[i64]

# Structures side by side, their parts numbered one after another. The parts next to part p are
# `near[starts[p]:starts[p + 1]]`, in order and each once.
struct JoinedParts:
    marks: mutable darray[i64]
    near: mutable darray[i64]
    starts: mutable darray[i64]

module Correspondence:
    private:
        def lower(left: i64, right: i64) -> bool:
            left < right

        def in_order(values: mutable darray[i64]) -> darray[i64] can[Abort.Panic, Unsafe.UncheckedIndex]:
            _ = |values|
                sort(&values, lower)
            values

        def neighbours[@held](parts: JoinedParts& @held, part: usize) -> view[i64] @held can[Abort.Panic]:
            parts.near[parts.starts[part].usize():parts.starts[part + 1].usize()]

        def is_near(parts: JoinedParts&, part: usize, other: i64) -> bool can[Abort.Panic]:
            any near in neighbours(parts, part) where near == other

        def joins_whole(joins: view[i64], parts: usize) -> bool can[Abort.Panic]:
            joins.len % 2 == 0 and (all join in 0..<joins.len / 2 where joins[2 * join] != joins[2 * join + 1]) and (all part in joins where part >= 0 and part.usize() < parts)

        def ends_whole(ends: view[i64], items: usize) -> bool can[Abort.Panic]:
            (ends[ends.len - 1] if ends.len > 0 else 0) == items.i64() and (all place in 0..<ends.len where ends[place] >= (ends[place - 1] if place > 0 else 0))

        def doubts_whole(doubts: StructureDoubts&, parts: usize) -> bool can[Abort.Panic]:
            joins_whole(doubts.joins, parts) and ends_whole(doubts.ways, doubts.joins.len / 2) and ends_whole(doubts.doubts, doubts.ways.len)

        # Each part's neighbours, from the joins written both ways round and put in order.
        def joined(marks: view[i64], joins: view[i64]) -> JoinedParts can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            count: i64 = marks.len.i64()
            near: darray[i64] =
                both: darray[i64] = in_order([joins[place] * count + joins[place + 1 - 2 * (place % 2)] for place in 0..<joins.len])
                [key for place, key in both.enumerate() if place == 0 or both[place - 1] != key]
            starts: darray[i64] =
                for part in 0..<count |starts: darray[i64] = [0], place: usize = 0| -> starts:
                    while place < near.count and near[place] / count == part |place|:
                        place <- place + 1
                    starts.push(place.i64())
            JoinedParts{marks: marks.clone(), near: [key % count for key in near], starts: starts}

        # A number for each part, the same for two parts exactly when they are described alike.
        def described_parts(parts: JoinedParts&) -> darray[i64] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            while true |numbers: darray[i64] = named(parts.marks[:]), kinds: i64 = distinct(parts.marks[:])| -> numbers:
                before: i64 = kinds
                numbers, kinds <- told_apart(parts, numbers[:])
                break if kinds == before

        # The numbers of marks in the order they are first met, and how many there are.
        def named(marks: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for mark in marks |numbers: darray[i64] = [], names: WordTable = WordTables::empty()| -> numbers:
                word: i64[1] = [mark]
                numbers.push(WordTables::intern(&names, word[:]))

        def distinct(marks: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            (number + 1 if number >= high else high for number in named(marks) with high: i64 = 0)

        # One round more: a part is told by its number and those of its neighbours in order.
        def told_apart(parts: JoinedParts&, numbers: view[i64]) -> (numbers: darray[i64], kinds: i64) can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            for part, number in numbers.enumerate() |told: darray[i64] = [], names: WordTable = WordTables::empty()| -> (told, WordTables::count(names)):
                _ = |told, names|
                    word: darray[i64] = [number, ...in_order([numbers[near.usize()] for near in neighbours(parts, part)])]
                    told.push(WordTables::intern(&names, word[:]))

        # The parts of the second structure under each number, and where each number's parts start.
        struct Classes:
            parts: darray[i64]
            starts: darray[i64]

        def classed(numbers: view[i64], kinds: usize) -> Classes can[Memory.Allocate, Abort.Panic]:
            starts: darray[i64] =
                counts: darray[i64] =
                    for number in numbers |counts: darray[i64] = [0 for _ in 0..<kinds]| -> counts:
                        counts[number.usize()] <- counts[number.usize()] + 1
                for count in counts |starts: darray[i64] = [0]| -> starts:
                    starts.push(starts[starts.count - 1] + count)
            parts: darray[i64] =
                for part, number in numbers.enumerate() |parts: darray[i64] = [0 for _ in numbers], next: darray[i64] = starts.clone()| -> parts:
                    parts[next[number.usize()].usize()] <- part.i64()
                    next[number.usize()] <- next[number.usize()] + 1
            Classes{parts: parts, starts: starts}

        # What is paired so far: the partner of each part of the first structure and the part of each partner, or -1.
        struct Pairing:
            partners: mutable darray[i64]
            parts: mutable darray[i64]

        # Whether two parts are joined to the same parts among those paired.
        def fits(first: JoinedParts&, second: JoinedParts&, paired: Pairing&, part: usize, partner: usize) -> bool can[Abort.Panic]:
            kept: i64 = (count + 1 for near in neighbours(first, part) if paired.partners[near.usize()] >= 0 with count: i64 = 0)
            met: i64 = (count + 1 for near in neighbours(second, partner) if paired.parts[near.usize()] >= 0 with count: i64 = 0)
            kept == met and (all near in neighbours(first, part) where paired.partners[near.usize()] < 0 or is_near(second, partner, paired.partners[near.usize()]))

        # The parts of the first structure in the order they are paired: those with the fewest partners first, then
        # those with the most joins.
        def pairing_order(first: JoinedParts&, numbers: view[i64], classes: Classes&) -> darray[i64] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            count: i64 = numbers.len.i64()
            keys: darray[i64] = in_order([((classes.starts[number.usize() + 1] - classes.starts[number.usize()]) * count + count - 1 - neighbours(first, part).len.i64()) * count + part.i64() for part, number in numbers.enumerate()])
            [key % count for key in keys]

        # Pair the parts in turn, going back where one fits nowhere. The partner of each part, or nothing.
        def sought(first: JoinedParts&, second: JoinedParts&, numbers: view[i64], classes: Classes&) -> darray[i64]? can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            order: darray[i64] = pairing_order(first, numbers, classes)
            paired: mutable Pairing = Pairing{partners: [-1 for _ in numbers], parts: [-1 for _ in numbers]}
            # Which partner of its class each part in turn is tried with.
            whole: bool = |paired|
                while place < order.count |paired, place: usize = 0, tried: darray[i64] = [0 for _ in order], whole: bool = true| -> whole:
                    if advanced(first, second, &paired, order[place].usize(), classes, numbers[order[place].usize()].usize(), &tried[place]):
                        place <- place + 1
                        continue
                    whole <- place > 0
                    break if not whole
                    tried[place] <- 0
                    place <- place - 1
                    released(&paired, order[place].usize())
            paired.partners.clone() if whole else null

        # Pair a part with the next partner that fits. Whether there was one.
        def advanced(first: JoinedParts&, second: JoinedParts&, paired: mutable Pairing&, part: usize, classes: Classes&, number: usize, tried: mutable i64&) -> bool can[Abort.Panic]:
            partner: i64 = partner_for(first, second, paired, part, classes, number, tried)
            if partner >= 0:
                paired.partners[part] <- partner
                paired.parts[partner.usize()] <- part.i64()
            partner >= 0

        def released(paired: mutable Pairing&, part: usize) -> void can[Abort.Panic]:
            paired.parts[paired.partners[part].usize()] <- -1
            paired.partners[part] <- -1

        # The next free partner of the class that fits, or -1. `tried` moves past it.
        def partner_for(first: JoinedParts&, second: JoinedParts&, paired: Pairing&, part: usize, classes: Classes&, number: usize, tried: mutable i64&) -> i64 can[Abort.Panic]:
            while tried < classes.starts[number + 1] - classes.starts[number] |tried| -> -1:
                partner: i64 = classes.parts[(classes.starts[number] + tried).usize()]
                tried <- tried + 1
                return partner if paired.parts[partner.usize()] < 0 and fits(first, second, paired, part, partner.usize())

        # The two structures side by side, the second's parts numbered after the first's.
        def paired_up(first: JoinedParts&, second: JoinedParts&) -> JoinedParts can[Memory.Allocate, Abort.Panic]:
            count: i64 = first.marks.count.i64()
            JoinedParts{marks: [...first.marks, ...second.marks], near: [...first.near, ...[near + count for near in second.near]], starts: [...first.starts, ...[start + first.near.count.i64() for start in second.starts[1:]]]}

        def renamed(first: JoinedParts&, second: JoinedParts&) -> darray[i64]? can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            return null if first.marks.count != second.marks.count or first.near.count != second.near.count
            numbers: darray[i64] =
                both: JoinedParts = paired_up(first, second)
                described_parts(both)
            theirs: Classes = classed(numbers[first.marks.count:], kinds_in(numbers[:]))
            return null if not as_many(classed(numbers[:first.marks.count], kinds_in(numbers[:])), theirs)
            sought(first, second, numbers[:first.marks.count], theirs)

        def kinds_in(numbers: view[i64]) -> usize:
            (number + 1 if number >= high else high for number in numbers with high: i64 = 0).usize()

        def as_many(mine: Classes&, theirs: Classes&) -> bool can[Abort.Panic]:
            all number in 0..<mine.starts.count where mine.starts[number] == theirs.starts[number]

        # How many readings doubts leave, or -1 where they are more than `most`.
        def reading_count(doubts: StructureDoubts&, most: i64) -> i64 can[Abort.Panic]:
            return 0 if any doubt in 0..<doubts.doubts.len where ways_of(doubts, doubt) == 0
            for doubt in 0..<doubts.doubts.len |count: i64 = 1| -> count:
                return -1 if count > most / ways_of(doubts, doubt)
                count <- count * ways_of(doubts, doubt)

        def ways_of(doubts: StructureDoubts&, doubt: usize) -> i64 can[Abort.Panic]:
            doubts.doubts[doubt] - (doubts.doubts[doubt - 1] if doubt > 0 else 0)

        def way_joins[@held](doubts: StructureDoubts& @held, way: usize) -> view[i64] @held can[Abort.Panic]:
            doubts.joins[2 * (doubts.ways[way - 1] if way > 0 else 0).usize():2 * doubts.ways[way].usize()]

        # The joins that no doubt names.
        def sure(joins: view[i64], doubts: StructureDoubts&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for join in 0..<joins.len / 2 |kept: darray[i64] = []| -> kept:
                continue if any doubted in 0..<doubts.joins.len / 2 where (doubts.joins[2 * doubted] == joins[2 * join] and doubts.joins[2 * doubted + 1] == joins[2 * join + 1]) or (doubts.joins[2 * doubted] == joins[2 * join + 1] and doubts.joins[2 * doubted + 1] == joins[2 * join])
                kept.extend(joins[2 * join:2 * join + 2])

        # Reading `number` of a structure: the joins that are sure with one way of each doubt. The next number takes the next
        # way of the last doubt.
        def read_as(marks: view[i64], certain: view[i64], doubts: StructureDoubts&, number: i64) -> JoinedParts can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            joins: darray[i64] =
                for back in 0..<doubts.doubts.len |joins: darray[i64] = certain.clone(), left: i64 = number| -> joins:
                    doubt: usize = doubts.doubts.len - 1 - back
                    joins.extend(way_joins(doubts, (doubts.doubts[doubt] - ways_of(doubts, doubt) + left % ways_of(doubts, doubt)).usize()))
                    left <- left / ways_of(doubts, doubt)
            joined(marks, joins[:])

        # How many joins the parts have, in order: the same for structures that are the same.
        def tally(parts: JoinedParts&) -> darray[i64] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            in_order([neighbours(parts, part).len.i64() for part in 0..<parts.marks.count])

        # The readings of a structure, or it alone as it was given where they are more than `most`.
        def readings_of(given: GivenStructure&, doubts: StructureDoubts&, most: i64) -> darray[JoinedParts] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            count: i64 = reading_count(doubts, most)
            return [joined(given.marks, given.joins)] if count < 0
            certain: darray[i64] = sure(given.joins, doubts)
            [read_as(given.marks, certain[:], doubts, number) for number in 0..<count]

    public:
        # A number for each part of several structures laid end to end, each ending at its place in `ends` with its
        # joins ending at its place in `join_ends`: the same for two parts exactly when they are described alike.
        def described(marks: view[i64], ends: view[i64], joins: view[i64], join_ends: view[i64]) -> darray[i64] error[StructureError] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            raise StructureError.Shape if ends.len != join_ends.len or joins.len % 2 != 0 or not ends_whole(ends, marks.len) or not ends_whole(join_ends, joins.len / 2)
            moved: darray[i64] =
                for place in 0..<ends.len |moved: darray[i64] = []| -> moved:
                    first: i64 = ends[place - 1] if place > 0 else 0
                    own: view[i64] = joins[2 * (join_ends[place - 1] if place > 0 else 0).usize():2 * join_ends[place].usize()]
                    raise StructureError.Shape if not joins_whole(own, (ends[place] - first).usize())
                    moved.extend([first + part for part in own])
            described_parts(joined(marks, moved[:]))

        # The part of the second structure that each part of the first is paired with, or nothing where no pairing
        # keeps marks and joins.
        def renaming(first: GivenStructure&, second: GivenStructure&) -> darray[i64]? error[StructureError] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            raise StructureError.Shape if not joins_whole(first.joins, first.marks.len) or not joins_whole(second.joins, second.marks.len)
            renamed(joined(first.marks, first.joins), joined(second.marks, second.joins))

        # How many readings a structure has, or the largest number where they are more.
        def readings(given: GivenStructure&, doubts: StructureDoubts&) -> i64 error[StructureError] can[Abort.Panic]:
            raise StructureError.Shape if not joins_whole(given.joins, given.marks.len) or not doubts_whole(doubts, given.marks.len)
            count: i64 = reading_count(doubts, Largest)
            count if count >= 0 else Largest

        # The joins of reading `number`, each once with the lower part first, in order.
        def reading(given: GivenStructure&, doubts: StructureDoubts&, number: i64) -> darray[i64] error[StructureError] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            raise StructureError.Shape if number < 0 or number >= try readings(given, doubts)
            read: JoinedParts = read_as(given.marks, sure(given.joins, doubts)[:], doubts, number)
            for part in 0..<given.marks.len |joins: darray[i64] = []| -> joins:
                for other in neighbours(&read, part) |joins|:
                    continue if other < part.i64()
                    joins.extend([part.i64(), other])

        const Largest: i64 = 0x7fffffffffffffff

        # Whether some reading of the first structure is the same as some reading of the second. One with more than
        # `most` readings is taken as it was given.
        def may_be_alike(first: GivenStructure&, second: GivenStructure&, mine: StructureDoubts&, theirs: StructureDoubts&, most: i64) -> bool error[StructureError] can[Memory.Allocate, Abort.Panic, Unsafe.UncheckedIndex]:
            raise StructureError.Shape if:
                not joins_whole(first.joins, first.marks.len) or not joins_whole(second.joins, second.marks.len)
                not doubts_whole(mine, first.marks.len) or not doubts_whole(theirs, second.marks.len)
            return false if first.marks.len != second.marks.len
            others: darray[JoinedParts] = readings_of(second, theirs, most)
            tallies: darray[darray[i64]] = [tally(other) for other in others]
            for reading in readings_of(first, mine, most) |found: bool = false| -> found:
                found <-
                    own: darray[i64] = tally(reading)
                    any place in 0..<others.count where WordTables::equal(own[:], tallies[place][:]) and renamed(reading, others[place]) is not null
                break if found
