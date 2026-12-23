"""
Probes, which read how the values at the slots of an observation stand to one another (THEORY §55).

A probe reads the value at a slot, or is made of other probes and reads something of what these read. A book gives each
probe a number, and one made alike has the same number, so what probes share is kept and read once. The parts of a probe
have smaller numbers than the probe itself.
"""
include "../planning_parts/word_table.elisa.inc"
include "../planner/rows.elisa.inc"

error ProbeError:
    # A number names no probe, or the counts do not fit together.
    Malformed
    # A probe has a slot that stands nowhere, or that a move takes nowhere.
    Unplaced
    # Readings of these kinds have no order, no step or no members.
    Unlike
    # A number is too large.
    TooLarge
    # The caller could not go on.
    Stopped

enum ProbeKind:
    # The value at a slot.
    Value
    # Whether two readings are the same.
    Same
    # Which of two readings is the greater: 1 for the second, -1 for the first, 0 for neither.
    Order
    # The second reading less the first.
    Step
    # The set made of two sets.
    Meld
    # The turns of a ring of places that carry the first set of places onto the second.
    Turn
    # Whether two sets have a member in common.
    Share
    # How many members a set has.
    Count
    # The set of what several probes read.
    Bag

# Which members of two sets a set made of them takes.
struct Melding:
    second_alone: bool
    first_alone: bool
    both: bool

# Each probe is a word: its kind, a number that goes with it (the slot of a value, the members a meld takes, the places of a
# ring, or 0) and the probes it is made of.
struct ProbeBook:
    memory: owned region
    words: mutable WordTable @memory

module Probes:
    private:
        const Head: usize = 2

        def code(kind: ProbeKind) -> i64:
            match kind:
                ProbeKind.Value: 0
                ProbeKind.Same: 1
                ProbeKind.Order: 2
                ProbeKind.Step: 3
                ProbeKind.Meld: 4
                ProbeKind.Turn: 5
                ProbeKind.Share: 6
                ProbeKind.Count: 7
                ProbeKind.Bag: 8

        def kind_of(code: i64) -> ProbeKind:
            match code:
                0: ProbeKind.Value
                1: ProbeKind.Same
                2: ProbeKind.Order
                3: ProbeKind.Step
                4: ProbeKind.Meld
                5: ProbeKind.Turn
                6: ProbeKind.Share
                7: ProbeKind.Count
                _: ProbeKind.Bag

        # Whether a probe of a kind has such a number and so many parts.
        def fits(kind: ProbeKind, detail: i64, parts: usize) -> bool:
            match kind:
                ProbeKind.Value: detail >= 0 and parts == 0
                ProbeKind.Meld: detail >= 0 and detail < 8 and parts == 2
                ProbeKind.Turn: detail >= 0 and parts == 2
                ProbeKind.Count: detail == 0 and parts == 1
                ProbeKind.Bag: detail == 0
                _: detail == 0 and parts == 2

        def pair(book: mutable ProbeBook&, kind: ProbeKind, detail: i64, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires holds(book, first) and holds(book, second)
            word: i64[4] = [code(kind), detail, first, second]
            WordTables::intern(&book.words, word[:])

        def add_slots(book: ProbeBook&, probe: i64, slots: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            if kind(book, probe) is ProbeKind.Value:
                slots.push(detail(book, probe))
            else:
                for part in parts(book, probe) |slots|:
                    add_slots(book, part, slots)

        def add_steps(book: ProbeBook&, probe: i64, steps: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            steps.push(probe) if kind(book, probe) is ProbeKind.Step
            for part in parts(book, probe) |steps|:
                add_steps(book, part, steps)

    public:
        def empty() -> ProbeBook can[Memory.Allocate]:
            region memory(1024)
            ProbeBook{memory: move memory, words: WordTables::empty()}

        # How many probes there are, which are numbered from 0.
        def count(book: ProbeBook&) -> i64:
            WordTables::count(&book.words)

        def holds(book: ProbeBook&, probe: i64) -> bool:
            probe >= 0 and probe < count(book)

        def kind(book: ProbeBook&, probe: i64) -> ProbeKind can[Abort.Panic]:
            requires holds(book, probe)
            kind_of(WordTables::entry(&book.words, probe)[0])

        def detail(book: ProbeBook&, probe: i64) -> i64 can[Abort.Panic]:
            requires holds(book, probe)
            WordTables::entry(&book.words, probe)[1]

        # The number that goes with a meld.
        def taking(how: Melding) -> i64:
            (1 if how.second_alone else 0) + (2 if how.first_alone else 0) + (4 if how.both else 0)

        def melding(book: ProbeBook&, probe: i64) -> Melding can[Abort.Panic]:
            taken: i64 = detail(book, probe)
            Melding{second_alone: taken & 1 != 0, first_alone: taken & 2 != 0, both: taken & 4 != 0}

        # A probe as it is written: the number of its kind in the order of `ProbeKind`, from 0 on, the number that goes with it and
        # the probes it is made of.
        def word[@storage](book: ProbeBook& @storage, probe: i64) -> view[i64] @storage can[Abort.Panic]:
            requires holds(book, probe)
            WordTables::entry(&book.words, probe)

        # The probe that is written so.
        def added(book: mutable ProbeBook&, word: view[i64]) -> i64 error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if word.len < Head or word[0] < 0 or word[0] > code(ProbeKind.Bag)
            raise ProbeError.Malformed if not fits(kind_of(word[0]), word[1], word.len - Head)
            raise ProbeError.Malformed if any part in word[Head:] where not holds(book, part)
            WordTables::intern(&book.words, word)

        # The probes that a probe is made of.
        def parts[@storage](book: ProbeBook& @storage, probe: i64) -> view[i64] @storage can[Abort.Panic]:
            requires holds(book, probe)
            WordTables::entry(&book.words, probe)[Head:]

        def value(book: mutable ProbeBook&, slot: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            word: i64[2] = [code(ProbeKind.Value), slot]
            WordTables::intern(&book.words, word[:])

        def same(book: mutable ProbeBook&, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            pair(book, ProbeKind.Same, 0, first, second)

        def order(book: mutable ProbeBook&, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            pair(book, ProbeKind.Order, 0, first, second)

        def step(book: mutable ProbeBook&, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            pair(book, ProbeKind.Step, 0, first, second)

        def meld(book: mutable ProbeBook&, how: Melding, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            pair(book, ProbeKind.Meld, taking(how), first, second)

        def turn(book: mutable ProbeBook&, ring: i64, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            pair(book, ProbeKind.Turn, ring, first, second)

        def share(book: mutable ProbeBook&, first: i64, second: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            pair(book, ProbeKind.Share, 0, first, second)

        def count_of(book: mutable ProbeBook&, held: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires holds(book, held)
            word: i64[3] = [code(ProbeKind.Count), 0, held]
            WordTables::intern(&book.words, word[:])

        def bag(book: mutable ProbeBook&, held: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires all probe in held where holds(book, probe)
            word: darray[i64] =
                for probe in held |word: darray[i64] = [code(ProbeKind.Bag), 0]| -> word:
                    word.push(probe)
            WordTables::intern(&book.words, word[:])

        # The slots that a probe is built from, one it names twice twice.
        def slots(book: ProbeBook&, probe: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            found: mutable darray[i64] = []
            _ = |found|
                add_slots(book, probe, &found)
            found

        # The steps that a probe is built from, itself first where it is one.
        def steps(book: ProbeBook&, probe: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            found: mutable darray[i64] = []
            _ = |found|
                add_steps(book, probe, &found)
            found

        # Marks some probes and all that they are made of.
        def needed(book: ProbeBook&, probes: view[i64]) -> darray[bool] can[Memory.Allocate, Abort.Panic]:
            requires all probe in probes where holds(book, probe)
            wanted: mutable darray[bool] = [false for _ in 0..<count(book)]
            _ = |wanted|
                for probe in probes |wanted|:
                    wanted[probe] <- true
                for back in 0..<wanted.count |wanted|:
                    probe: usize = wanted.count - 1 - back
                    if wanted[probe]:
                        for part in parts(book, probe.i64()) |wanted|:
                            wanted[part] <- true
            wanted
