"""
A record of askings that grows (THEORY §76.13, §76.20, §76.21), and what it says they are worth.

Places and askings have numbers from 0 that the caller gives. An option is one asking at one place, and a way is an option with
a later place. Both are numbered in the order in which they are first recorded, which is the order in which equals are taken.
"""
include "./worth.elisa.inc"
include "../planning_parts/word_table.elisa.inc"

struct AskingBook:
    memory: owned region
    bands: usize
    # One more than the greatest number of a place that was recorded.
    places: mutable usize
    # The place and the asking of each option, and the option and the later place of each way.
    offered: mutable WordTable @memory
    led: mutable WordTable @memory
    # What `AskingRecord` reads: the place of each option, the option and later place of each way, and the counts.
    options: mutable darray[i64] @memory
    ways: mutable darray[i64] @memory
    counts: mutable darray[f64] @memory
    answers: mutable darray[f64] @memory
    # The places where an answer was judged, in the order in which that was first so.
    judged: mutable darray[i64] @memory
    # How many askings and judged answers were noted.
    noted: mutable i64

# What the askings of a book were worth when it was valued.
struct AskingWorths:
    memory: owned region
    bands: usize
    places: usize
    options: usize
    pull: f64
    # An option is taken over a plainer one where it is told apart by so many standard errors, or below 0 where it is worth more.
    told: f64
    cells: mutable darray[f64] @memory
    # The options at each place in the order recorded, one place after another, and where each begins.
    listed: mutable darray[i64] @memory
    starts: mutable darray[i64] @memory

# How a book is valued. The charges and prices are those of the options.
struct AskingTerms:
    charges: view[f64]
    prices: view[f64]
    middles: view[f64]
    pull: f64
    sweeps: usize
    told: f64

# Where an inquiry stands: the place, the best chance as stated and the same as read.
struct AskingStand:
    place: i64
    chance: f64
    stated: f64

module AskingBooks:
    private:
        const MostPlaces: i64 = 2147483648

        def grown(values: mutable darray[f64]&, count: usize) -> void can[Memory.Allocate]:
            for _ in values.count..<count |values|:
                values.push(0.0)

        # Room for the answers judged at a place.
        def opened_place(book: mutable AskingBook&, place: i64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if place < 0 or place >= MostPlaces
            if place.usize() >= book.places:
                book.places <- place.usize() + 1
                grown(&book.answers, 2 * book.places * book.bands)

        def option_at(book: mutable AskingBook&, place: i64, asking: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            option: i64 = WordTables::intern(&book.offered, [place, asking][:])
            if option == book.options.count.i64():
                book.options.push(place)
            option

        # The way that an asking led, which begins with no counts.
        def way(book: mutable AskingBook&, place: i64, asking: i64, later: i64) -> i64 error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if asking < 0
            try opened_place(book, place)
            try opened_place(book, later)
            led_way(book, option_at(book, place, asking), later)

        def led_way(book: mutable AskingBook&, taken: i64, later: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            number: i64 = WordTables::intern(&book.led, [taken, later][:])
            if 2 * number == book.ways.count.i64():
                book.ways.extend([taken, later])
                grown(&book.counts, book.counts.count + book.bands * book.bands)
            number

        def was_judged(book: AskingBook&, place: i64) -> bool can[Abort.Panic]:
            any at in 0..<book.bands where book.answers[2 * (place.usize() * book.bands + at)] > 0.0

        def share(chance: f64) -> bool:
            chance >= 0.0 and chance <= 1.0

        def counted(value: f64) -> bool:
            value >= 0.0 and value - value == 0.0

    public:
        def opened(bands: i64) -> AskingBook error[AskingError] can[Memory.Allocate]:
            raise AskingError.Setting if bands < 1
            region memory(4096)
            AskingBook{memory: move memory, bands: bands.usize(), places: 0, offered: WordTables::empty(), led: WordTables::empty(), options: [], ways: [], counts: [], answers: [], judged: [], noted: 0}

        def record[@storage](book: AskingBook& @storage) -> AskingRecord @storage:
            AskingRecord{bands: book.bands, places: book.places, options: book.options[:], ways: book.ways[:], counts: book.counts[:], answers: book.answers[:]}

        # The number of an option, or -1.
        def option(book: AskingBook&, place: i64, asking: i64) -> i64 can[Abort.Panic]:
            WordTables::find(&book.offered, [place, asking][:])

        def asking_of(book: AskingBook&, option: i64) -> i64 can[Abort.Panic]:
            WordTables::entry(&book.offered, option)[1]

        # Notes askings that all led from one place to another, each from a best chance to one.
        def note(book: mutable AskingBook&, place: i64, asking: i64, later: i64, before: view[f64], after: view[f64]) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Shape if before.len != after.len
            raise AskingError.Setting if (any chance in before where not share(chance)) or (any chance in after where not share(chance))
            _ = |book|
                first: usize = (try way(book, place, asking, later)).usize() * book.bands * book.bands
                try AskingWorth::note(book.counts[first:first + book.bands * book.bands], book.bands, before, after)
            book.noted <- book.noted + before.len.i64()

        # Sets the counts of a way as another record has them.
        def restore(book: mutable AskingBook&, place: i64, asking: i64, later: i64, table: view[f64]) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Shape if table.len != book.bands * book.bands or (any value in table where not counted(value))
            first: usize = (try way(book, place, asking, later)).usize() * table.len
            book.counts[first:first + table.len] <- table

        # Sets how many answers were judged at a place and what they were paid, as another record has them.
        def restore_answers(book: mutable AskingBook&, place: i64, table: view[f64]) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Shape if table.len != 2 * book.bands or (any value in table where not counted(value))
            try opened_place(book, place)
            if not was_judged(book, place) and any at in 0..<book.bands where table[2 * at] > 0.0:
                book.judged.push(place)
            book.answers[2 * place.usize() * book.bands:2 * place.usize() * book.bands + table.len] <- table

        # Notes that an answer was paid a share.
        def judge(book: mutable AskingBook&, place: i64, chance: f64, paid: f64) -> void error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if not share(chance) or not share(paid)
            try opened_place(book, place)
            if not was_judged(book, place):
                book.judged.push(place)
            _ = |book|
                first: usize = 2 * place.usize() * book.bands
                try AskingWorth::judge(book.answers[first:first + 2 * book.bands], book.bands, chance, paid)
            book.noted <- book.noted + 1

        # How often an asking was made at a place from the band of a chance.
        def times(book: AskingBook&, place: i64, asking: i64, chance: f64) -> f64 error[AskingError] can[Abort.Panic]:
            raise AskingError.Setting if not share(chance)
            found: i64 = option(book, place, asking)
            return 0.0 if found < 0
            try AskingWorth::times(record(book), found, chance)

        # How often an inquiry stood at a place in the band of a chance, and asked or gave an answer that was judged.
        def visits(book: AskingBook&, place: i64, chance: f64) -> f64 error[AskingError] can[Abort.Panic]:
            raise AskingError.Setting if not share(chance)
            return 0.0 if place < 0 or place >= book.places.i64()
            try AskingWorth::visits(record(book), place.usize(), chance)

module AskingValues:
    private:
        # The options of each place, one place after another in the order recorded.
        def listing(book: AskingBook&) -> (starts: darray[i64], listed: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            starts: mutable darray[i64] = for place in book.options |starts: darray[i64] = [0 for _ in 0..<(book.places + 1)]| -> starts:
                starts[place + 1] <- starts[place + 1] + 1
            for place in 0..<book.places |starts|:
                starts[place + 1] <- starts[place + 1] + starts[place]
            for option, place in book.options.enumerate() |listed: darray[i64] = [0 for _ in book.options], next: darray[i64] = starts.clone()| -> (starts, listed):
                listed[next[place]] <- option.i64()
                next[place] <- next[place] + 1

        # The record as it was valued, beside the answers judged by now.
        def beside[@storage](worths: AskingWorths& @storage, book: AskingBook& @storage) -> ValuedRecord @storage:
            ValuedRecord{bands: worths.bands, places: worths.places, options: worths.options, pull: worths.pull, cells: worths.cells[:], answers: book.answers[:]}

        # A place recorded later than the book was valued, or never, has a number past all others.
        def place_of(worths: AskingWorths&, place: i64) -> usize:
            place.usize() if place >= 0 else (1 << 40).usize()

        # What an option is worth, or not a number where it was recorded later or never.
        def worth_of(worths: AskingWorths&, book: AskingBook&, stand: AskingStand, option: i64) -> f64 error[AskingError] can[Abort.Panic]:
            return 0.0 / 0.0 if option < 0 or option >= worths.options.i64()
            taken: AskingTaken = try AskingWorth::offer(beside(worths, book), place_of(worths, stand.place), stand.chance, stand.stated, [option][:], -1.0)
            taken.worth if taken.choice >= 0 else 0.0 / 0.0

        # The number of an option that the worths know, or -1.
        def option_in_time(worths: AskingWorths&, book: AskingBook&, place: i64, asking: i64) -> i64 can[Abort.Panic]:
            option: i64 = AskingBooks::option(book, place, asking)
            option if option < worths.options.i64() else -1

        # The options recorded at a place.
        def options_at[@storage](worths: AskingWorths& @storage, place: i64) -> view[i64] @storage can[Abort.Panic]:
            return worths.listed[0:0] if place < 0 or place >= worths.places.i64()
            worths.listed[worths.starts[place]:worths.starts[place + 1]]

    public:
        # The middle of each band, which stands for its chances.
        def middles(bands: usize) -> darray[f64] can[Memory.Allocate]:
            [(band.f64() + 0.5) / bands.f64() for band in 0..<bands]

        # What a record without askings is worth.
        def unvalued(bands: usize, pull: f64, told: f64) -> AskingWorths can[Memory.Allocate]:
            region memory(256)
            AskingWorths{memory: move memory, bands: bands, places: 0, options: 0, pull: pull, told: told, cells: [], listed: [], starts: [0]}

        def valued(book: AskingBook&, terms: AskingTerms) -> AskingWorths error[AskingError] can[Memory.Allocate, Abort.Panic]:
            raise AskingError.Setting if terms.told != terms.told
            region memory(4096)
            cells: mutable darray[f64] @memory = [0.0 for _ in 0..<AskingWorth::cells_for(book.bands, book.places, book.options.count)]
            try AskingWorth::value(AskingBooks::record(book), AskingRule{charges: terms.charges, prices: terms.prices, middles: terms.middles, pull: terms.pull, sweeps: terms.sweeps}, cells[:])
            starts, listed = listing(book)
            AskingWorths{memory: move memory, bands: book.bands, places: book.places, options: book.options.count, pull: terms.pull, told: terms.told, cells: cells, listed: listed, starts: starts}

        # What an asking is worth, or not a number where it was not recorded there in time.
        def of(worths: AskingWorths&, book: AskingBook&, stand: AskingStand, asking: i64) -> f64 error[AskingError] can[Abort.Panic]:
            try worth_of(worths, book, stand, AskingBooks::option(book, stand.place, asking))

        # The same where `OptionWorths` says what answering there is had at.
        def of_by(worths: AskingWorths&, book: AskingBook&, stand: AskingStand, asking: i64) -> f64 error[AskingError] can[OptionWorths, Abort.Panic]:
            option: i64 = option_in_time(worths, book, stand.place, asking)
            return 0.0 / 0.0 if option < 0
            try AskingWorth::worth_by(beside(worths, book), place_of(worths, stand.place), stand.chance, option)

        def answer(worths: AskingWorths&, book: AskingBook&, stand: AskingStand) -> f64 error[AskingError] can[Abort.Panic]:
            try AskingWorth::answer(beside(worths, book), place_of(worths, stand.place), stand.chance, stand.stated)

        # What is had there by the rule, all the options being open.
        def had(worths: AskingWorths&, book: AskingBook&, stand: AskingStand) -> f64 error[AskingError] can[Abort.Panic]:
            try AskingWorth::had(beside(worths, book), place_of(worths, stand.place), stand.chance, stand.stated, options_at(worths, stand.place), worths.told)

        # The place among the open askings of the one to set beside the answer, or -1, and its worth. An asking below 0, or one
        # that was not recorded there in time, has none.
        def offer(worths: AskingWorths&, book: AskingBook&, stand: AskingStand, open: view[i64]) -> AskingTaken error[AskingError] can[Memory.Allocate, Abort.Panic]:
            known, options =
                for at, asking in open.enumerate() |known: darray[i64] = [], options: darray[i64] = []| -> (known, options):
                    option: i64 = AskingBooks::option(book, stand.place, asking)
                    if option >= 0 and option < worths.options.i64():
                        known.push(at.i64())
                        options.push(option)
            taken: AskingTaken = try AskingWorth::offer(beside(worths, book), place_of(worths, stand.place), stand.chance, stand.stated, options[:], worths.told)
            AskingTaken{choice: known[taken.choice] if taken.choice >= 0 else -1, worth: taken.worth}

        # The same among all the open askings where `OptionWorths` says what they are worth, recorded or not.
        def offer_by(worths: AskingWorths&, book: AskingBook&, stand: AskingStand, open: view[i64]) -> AskingTaken error[AskingError] can[OptionWorths, Memory.Allocate, Abort.Panic]:
            options: darray[i64] = [option_in_time(worths, book, stand.place, asking) for asking in open]
            try AskingWorth::offer_by(beside(worths, book), place_of(worths, stand.place), stand.chance, options[:], worths.told)

        def scatter(worths: AskingWorths&, book: AskingBook&, chance: f64, option: i64) -> f64 error[AskingError] can[Abort.Panic]:
            try AskingWorth::scatter(beside(worths, book), chance, option)

        # What is had there by one who takes an asking where it is worth more than answering, as the record has it paid.
        def following(worths: AskingWorths&, book: AskingBook&, stand: AskingStand, taken: i64, worth: f64, answered: f64) -> f64 error[AskingError] can[Abort.Panic]:
            return answered if worth <= answered
            option: i64 = option_in_time(worths, book, stand.place, taken)
            raise AskingError.Unrecorded if option < 0
            try AskingWorth::following(beside(worths, book), stand.chance, option, worth, answered)

        # The askings recorded at a place when the book was valued, in that order.
        def askings_at(worths: AskingWorths&, book: AskingBook&, place: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [AskingBooks::asking_of(book, option) for option in options_at(worths, place)]
