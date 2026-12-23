"""
What probes read of an observation (THEORY §55, §60). The caller has the observation and what its values do: their equality, their
order, their steps and their sets.

A reading is a number that the caller gives it. 0 and 1 are false and true, 2, 3 and 4 the numbers -1, 0 and 1, and a number
below 0 is nothing. Where a probe reads nothing of one of its parts, it reads nothing.
"""
include "./composing.elisa.inc"

effect ReadingCaller:
    # The value at a slot. This and every other answer is the number of a reading, or -1 for nothing, or less to stop.
    def value(slot: i64) -> i64

    # The second reading less the first.
    def step(first: i64, second: i64) -> i64

    # The set of the members of two sets that a meld takes.
    def meld(how: Melding, first: i64, second: i64) -> i64

    # The turns of a ring that carry the first set of places onto the second.
    def turn(ring: i64, first: i64, second: i64) -> i64

    def count(held: i64) -> i64

    def bag(held: view[i64]) -> i64

    # Whether two readings are the same, or two sets share a member: 1 or 0, or less to stop.
    def same(first: i64, second: i64) -> i64

    def share(first: i64, second: i64) -> i64

    # 1 where the second reading is the greater, -1 where the first is, 0 for neither, and less to stop.
    def order(first: i64, second: i64) -> i64

# How many readings lines keep, by the groups of `LineReadings`.
struct KeptReadings:
    fixing: i64
    counting: i64
    loose: i64

# What some lines are read for, each line alike: the probes line after line, then the parts of the bags of the last. `size` is
# how many probes a line has, of which the first `fixing` and the `counting` after them make the first two groups.
struct ReadLines:
    probes: darray[i64]
    lines: usize
    size: usize
    fixing: usize
    counting: usize

module Reading:
    public:
        const Nothing: i64 = -1
        const False: i64 = 0
        const Negative: i64 = 2
        const Zero: i64 = 3
        const Reserved: i64 = 5

        # The readings of some probes, each reading asked for once.
        def of(book: ProbeBook&, probes: view[i64]) -> darray[i64] error[ProbeError] can[ReadingCaller, Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if any probe in probes where not Probes::holds(book, probe)
            readings: darray[i64] =
                wanted: darray[bool] = Probes::needed(book, probes)
                for probe in 0..<wanted.count.i64() |readings: darray[i64] = []| -> readings:
                    readings.push((try read(book, readings[:], probe)) if wanted[probe] else Nothing)
            [readings[probe] for probe in probes]

        # What there is to read of lines of the same length, one after another in `slots`.
        def lines_of(book: mutable ProbeBook&, slots: view[i64], lines: usize, sets: bool, ring: i64) -> ReadLines error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if lines == 0 or slots.len % lines != 0
            first: LineReadings = try ProbeComposing::told(book, slots[:slots.len / lines], sets, ring)
            size: usize = first.fixing.count + first.counting.count + first.loose.count
            probes: darray[i64] = |book|
                every: darray[i64] = try every_line(book, slots, lines, sets, ring)
                with_last_parts(book, every[:], size)
            ReadLines{probes: probes, lines: lines, size: size, fixing: first.fixing.count, counting: first.counting.count}

        # How many readings of each group of `told` the lines before the last agree on and the last keeps. That sets are not
        # made in some way, or not turned alike, does not turn on the last slot and is counted in the last group. What a line
        # holds between its slots is counted as fixing the last where the slots before it hold all but one of it. A reading that
        # the lines before differ in, or that is nothing in one of them, says nothing of the last.
        def kept(book: ProbeBook&, read: ReadLines&) -> KeptReadings error[ProbeError] can[ReadingCaller, Memory.Allocate, Abort.Panic]:
            readings: darray[i64] = try of(book, read.probes[:])
            for place in 0..<read.size |counts: i64[3] = []| -> KeptReadings{fixing: counts[0], counting: counts[1], loose: counts[2]}:
                if try agreed(readings[:read.lines * read.size], read.size, place):
                    group: usize = try group_of(book, read, readings[:], place)
                    counts[group] <- counts[group] + 1

    private:
        def answered(reading: i64) -> i64 error[ProbeError]:
            raise ProbeError.Stopped if reading < Nothing
            reading

        def told(answer: i64) -> bool error[ProbeError]:
            raise ProbeError.Stopped if answer < 0
            answer != 0

        def truth(answer: i64) -> i64 error[ProbeError]:
            1 if (try told(answer)) else False

        def compared(first: i64, second: i64) -> i64 error[ProbeError] can[ReadingCaller]:
            sign: i64 = ReadingCaller.order(first, second)
            raise ProbeError.Stopped if sign < -1
            Zero + sign

        def bagged(book: ProbeBook&, readings: view[i64], probe: i64) -> i64 error[ProbeError] can[ReadingCaller, Memory.Allocate, Abort.Panic]:
            held: darray[i64] = [readings[part] for part in Probes::parts(book, probe)]
            try answered(ReadingCaller.bag(held[:]))

        # What a probe reads, where `readings` has what the probes before it do.
        def read(book: ProbeBook&, readings: view[i64], probe: i64) -> i64 error[ProbeError] can[ReadingCaller, Memory.Allocate, Abort.Panic]:
            parts: view[i64] = Probes::parts(book, probe)
            return Nothing if any part in parts where readings[part] < 0
            match Probes::kind(book, probe):
                ProbeKind.Value: try answered(ReadingCaller.value(Probes::detail(book, probe)))
                ProbeKind.Same: try truth(ReadingCaller.same(readings[parts[0]], readings[parts[1]]))
                ProbeKind.Order: try compared(readings[parts[0]], readings[parts[1]])
                ProbeKind.Step: try answered(ReadingCaller.step(readings[parts[0]], readings[parts[1]]))
                ProbeKind.Meld: try answered(ReadingCaller.meld(Probes::melding(book, probe), readings[parts[0]], readings[parts[1]]))
                ProbeKind.Turn: try answered(ReadingCaller.turn(Probes::detail(book, probe), readings[parts[0]], readings[parts[1]]))
                ProbeKind.Share: try truth(ReadingCaller.share(readings[parts[0]], readings[parts[1]]))
                ProbeKind.Count: try answered(ReadingCaller.count(readings[parts[0]]))
                ProbeKind.Bag: try bagged(book, readings, probe)

        # The readings of every line, group after group and line after line.
        def every_line(book: mutable ProbeBook&, slots: view[i64], lines: usize, sets: bool, ring: i64) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            long: usize = slots.len / lines
            for line in 0..<lines |book, probes: darray[i64] = []| -> probes:
                read: LineReadings = try ProbeComposing::told(book, slots[line * long:(line + 1) * long], sets, ring)
                probes.extend(read.fixing[:])
                probes.extend(read.counting[:])
                probes.extend(read.loose[:])

        # Some probes, and after them the parts of those of the last line that are bags.
        def with_last_parts(book: ProbeBook&, probes: view[i64], size: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for probe in probes[probes.len - size:] |asked: darray[i64] = probes.clone()| -> asked:
                asked.extend(Probes::parts(book, probe)) if Probes::kind(book, probe) is ProbeKind.Bag

        # Whether every line reads the same, and something.
        def agreed(readings: view[i64], size: usize, place: usize) -> bool error[ProbeError] can[ReadingCaller, Abort.Panic]:
            return false if readings[place] < 0
            for line in 1..<readings.len / size:
                other: i64 = readings[line * size + place]
                return false if other < 0
                return false if not try told(ReadingCaller.same(other, readings[place]))
            true

        # Whether the slots of a line before its last hold all but one of what the line does, by what is read of each.
        def last_alone(held: view[i64]) -> bool error[ProbeError] can[ReadingCaller, Abort.Panic]:
            for one in held[:held.len - 1]:
                return false if try told(ReadingCaller.same(held[held.len - 1], one))
            true

        # The group that a reading kept by every line counts in.
        def group_of(book: ProbeBook&, read: ReadLines&, readings: view[i64], place: usize) -> usize error[ProbeError] can[ReadingCaller, Abort.Panic]:
            return 2 if readings[place] == False
            _ =
                last_line: view[i64] = read.probes[(read.lines - 1) * read.size:read.lines * read.size]
                last: i64 = last_line[place]
                if Probes::kind(book, last) is ProbeKind.Bag:
                    first: usize = read.lines * read.size + parts_before(book, last_line, place)
                    parts: view[i64] = Probes::parts(book, last)
                    if try last_alone(readings[first:first + parts.len]):
                        return 1 if Probes::kind(book, parts[0]) is ProbeKind.Count else 0
            0 if place < read.fixing else 1 if place < read.fixing + read.counting else 2

        # How many parts of bags of the last line come before those of the one at a place.
        def parts_before(book: ProbeBook&, last: view[i64], place: usize) -> usize can[Abort.Panic]:
            (count + Probes::parts(book, probe).len for probe in last[:place] if Probes::kind(book, probe) is ProbeKind.Bag with count: usize = 0)
