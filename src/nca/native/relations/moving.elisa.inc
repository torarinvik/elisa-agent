"""Probes at other slots than those they were made for: at every place that stands alike, or where moves take them (THEORY §55.7, §59.4)."""
include "./composing.elisa.inc"

extend ProbeComposing:
    private:
        # A probe of the same make on other slots: `slots` says where each goes, or less than 0.
        def image(book: mutable ProbeBook&, probe: i64, slots: view[i64]) -> i64 error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            if Probes::kind(book, probe) is ProbeKind.Value:
                slot: i64 = Probes::detail(book, probe)
                raise ProbeError.Unplaced if slot < 0 or slot >= slots.len.i64() or slots[slot] < 0
                return Probes::value(book, slots[slot])
            word: darray[i64] = WordTables::entry(&book.words, probe).clone()
            made: darray[i64] =
                for part in word[2:] |book, made: darray[i64] = [word[0], word[1]]| -> made:
                    made.push(try image(book, part, slots))
            WordTables::intern(&book.words, made[:])

        def place_of(places: SlotPlaces, slot: i64) -> view[i64] can[Abort.Panic]:
            places.numbers[slot.usize() * places.width:(slot.usize() + 1) * places.width]

        # Whether a place comes after another, by the first number in which they differ.
        def after(place: view[i64], other: view[i64]) -> bool can[Abort.Panic]:
            for at in 0..<place.len:
                return place[at] > other[at] if place[at] != other[at]
            false

        # The last of the places at which some slots stand.
        def last_place(places: SlotPlaces, slots: view[i64]) -> i64 can[Abort.Panic]:
            requires slots.len > 0
            for slot in slots |last: i64 = slots[0]| -> last:
                last <- slot if after(place_of(places, slot), place_of(places, last)) else last

        # Where the slots of a step go when the last of its places, that of slot `home`, goes to that of `slot`, or nothing where
        # no slot stands at one of these places. `standing` numbers the places, and `slots_at` has the slot at each.
        def carried(places: SlotPlaces, standing: WordTable&, slots_at: view[i64], held: view[i64], home: i64, slot: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            for one in held |there: darray[i64] = [0 for _ in 0..<places.width], moved: darray[i64] = [-1 for _ in 0..<places.numbers.len / places.width]| -> moved:
                for at in 0..<places.width |there|:
                    there[at] <- place_of(places, one)[at] - place_of(places, home)[at] + place_of(places, slot)[at]
                place: i64 = WordTables::find(standing, there[:])
                return null if place < 0
                moved[one] <- slots_at[place]

        def numbered_places(places: SlotPlaces, count: i64) -> (standing: WordTable, slots_at: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for slot in 0..<count |standing: WordTable = WordTables::empty(), slots_at: darray[i64] = []| -> (standing, slots_at):
                place: i64 = WordTables::intern(&standing, place_of(places, slot))
                if place == slots_at.count.i64():
                    slots_at.push(slot)
                else:
                    slots_at[place] <- slot

        # The steps that some probes are built from, each once.
        def steps_of(book: ProbeBook&, held: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for probe in held |met: NumberMap = NumberMaps::empty(), found: darray[i64] = []| -> found:
                steps: darray[i64] = Probes::steps(book, probe)
                add_new(&met, steps[:], &found)

        # A sameness and the same sameness written the other way round are one: the probe of theirs with the smaller number.
        def one_of_two(book: mutable ProbeBook&, probe: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return probe if Probes::kind(book, probe) is not ProbeKind.Same
            other: i64 = |book|
                parts: i64[2] = [Probes::parts(book, probe)[place] for place in 0..<2]
                Probes::same(book, parts[1], parts[0])
            other if other < probe else probe

    public:
        # Probes one storey above those held: each step that they are built from is moved to every place where all its slots
        # stand, and the analogies between what is read there are offered, each once.
        def lifted(book: mutable ProbeBook&, held: view[i64], places: SlotPlaces) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if any probe in held where not Probes::holds(book, probe)
            found: mutable darray[i64] = []
            _ = |book, found|
                count: i64 = try placed(places)
                stand = numbered_places(places, count)
                for step in steps_of(book, held) |book, found, met: NumberMap = NumberMaps::empty()|:
                    slots: darray[i64] = Probes::slots(book, step)
                    raise ProbeError.Unplaced if any slot in slots where slot < 0 or slot >= count
                    offered: darray[i64] = try raised(book, step, slots[:], places, count, &stand.standing, stand.slots_at[:])
                    add_new(&met, offered[:], &found)
            found

        # Each probe at every place that the moves take it to, each once. A move has the slot that each of `slots` slots goes to,
        # or less than 0.
        def moved(book: mutable ProbeBook&, probes: view[i64], moves: view[i64], slots: usize) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            raise ProbeError.Malformed if any probe in probes where not Probes::holds(book, probe)
            raise ProbeError.Malformed if moves.len > 0 and (slots == 0 or moves.len % slots != 0)
            for probe in probes |book, met: NumberMap = NumberMaps::empty(), found: darray[i64] = []| -> found:
                for number in 0..<(moves.len / slots if slots > 0 else 0) |book, met, found|:
                    there: i64 = try image(book, probe, moves[number * slots:(number + 1) * slots])
                    name: i64 = one_of_two(book, there)
                    if not NumberMaps::holds(&met, name):
                        NumberMaps::put(&met, name, 1)
                        found.push(there)

    private:
        # The analogies between a step at every place where all its slots stand.
        def raised(book: mutable ProbeBook&, step: i64, held: view[i64], places: SlotPlaces, count: i64, standing: WordTable&, slots_at: view[i64]) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            slots: mutable darray[i64] = []
            readings: mutable darray[i64] = []
            found: mutable darray[i64] = []
            _ = |book, slots, readings, found|
                for slot in 0..<count |book, slots, readings|:
                    if carried(places, standing, slots_at, held, last_place(places, held), slot) is there:
                        slots.push(slot)
                        readings.push(try image(book, step, there[:]))
                add_analogies(book, places, slots[:], readings[:], PairReading.Step, &found)
            found
