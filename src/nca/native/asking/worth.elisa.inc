"""
What recorded askings are worth (§76.13 to §76.23). A record counts, for each
way an asking led from one place to another, how often it did so from a band of
the best chance to a band. An option is one asking at one place. It is worth
the share left after its charge of what is had where it leads: there the larger
of what answering is had at and of what the best option is worth.
"""
include "std:elisacore_math.elisa"

error AskingError:
    # The arrays do not belong together.
    Shape
    # A place, an option, a chance, a share or a count is out of range.
    Setting
    # An asking that was recorded has no charge.
    Charge
    # An asking was given a worth, which the record alone can weigh further, where it was never recorded.
    Unrecorded
    # Whoever states the worths, or keeps what an asker learns, can't go on.
    Stopped

struct AskingRecord:
    bands: usize
    places: usize
    # Each option's place. Options and ways stand in the order they were first recorded.
    options: view[i64]
    # Each way's option and the place it leads to.
    ways: view[i64]
    # For each way a table with a row for each band before and a column for each band after.
    counts: view[f64]
    # For each place and band, how many answers given there were judged, and the share they were paid in all.
    answers: view[f64]

struct AskingRule:
    # The share each option is charged, and what its limit adds to that where the rule weighs it.
    charges: view[f64]
    prices: view[f64]
    # The chance each band stands for.
    middles: view[f64]
    # How many answers' weight pulls what was judged toward the chance.
    pull: f64
    # How often at most a record whose askings lead back is swept.
    sweeps: usize

# A record as it was valued, beside the answers judged by now.
struct ValuedRecord:
    bands: usize
    places: usize
    options: usize
    pull: f64
    cells: view[f64]
    answers: view[f64]

struct AskingTaken:
    # The place in the list of open options, or -1 to answer.
    choice: i64
    # What it is worth, or what answering is had at.
    worth: f64

# What the options at the place of an inquiry are worth, as `AskingWorth::offer_by` weighs them. A record says it in `offer`.
effect OptionWorths:
    # What the option at a place of the open ones is worth, or not a number where that is not known.
    def worth(place: usize, option: i64) -> f64 error[AskingError]
    # The squared standard error of that.
    def scatter(option: i64) -> f64 error[AskingError]
    # What answering is had at.
    def answer() -> f64 error[AskingError]

module AskingWorth:
    private:
        # How far two amounts may lie apart and count as the same.
        const Within: f64 = 1.0e-9

        # The options of each place and the ways of each option, one after another, with where each begins.
        struct Order:
            options: darray[i64]
            option_starts: darray[i64]
            ways: darray[i64]
            way_starts: darray[i64]

        # All that valuing a record needs of it, whatever the charges.
        struct Prepared:
            order: Order
            # The places in the order they are valued, and how often at most.
            settled: darray[i64]
            sweeps: usize
            # For each option and band, how often it was taken there.
            seen: darray[f64]
            # The counts as shares of those.
            shares: darray[f64]
            # For each place and band, what answering is had at.
            leaves: darray[f64]

        struct Grouping:
            members: darray[i64]
            starts: darray[i64]

        def share(value: f64) -> bool:
            value >= 0.0 and value <= 1.0

        def count(value: f64) -> bool:
            value >= 0.0 and value - value == 0.0

        # KEYS' places sorted by key, equals in their order.
        def grouping(keys: view[i64], kinds: usize) -> Grouping can[Abort.Panic, Memory.Allocate]:
            starts: mutable darray[i64] = for key in keys |starts: mutable darray[i64] = [0 for _ in 0..<kinds + 1]| -> starts:
                starts[key.usize() + 1] <- starts[key.usize() + 1] + 1
            for kind in 0..<kinds |starts|:
                starts[kind + 1] <- starts[kind + 1] + starts[kind]
            members: darray[i64] = for index, key in keys.enumerate() |members: mutable darray[i64] = [0 for _ in keys], next: mutable darray[i64] = starts.clone()| -> members:
                members[next[key]] <- index.i64()
                next[key] <- next[key] + 1
            Grouping{members: members, starts: starts}

        # The options of each place in turn, and the ways in that order of their options.
        def ordered(record: AskingRecord) -> Order can[Abort.Panic, Memory.Allocate]:
            by_place = grouping(record.options, record.places)
            by_option =
                keys: darray[i64] =
                    ranks: darray[i64] = for rank, option in by_place.members.enumerate() |ranks: mutable darray[i64] = [0 for _ in record.options]| -> ranks:
                        ranks[option] <- rank.i64()
                    [ranks[record.ways[2 * way]] for way in 0..<record.ways.len / 2]
                grouping(keys[:], record.options.len)
            Order{options: by_place.members, option_starts: by_place.starts, ways: by_option.members, way_starts: by_option.starts}

        def checked(record: AskingRecord, rule: AskingRule, cells: usize) -> void error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if:
                record.bands == 0 or record.ways.len % 2 != 0
                record.counts.len != record.ways.len / 2 * record.bands * record.bands
                record.answers.len != 2 * record.places * record.bands
                rule.charges.len != record.options.len or rule.prices.len != record.options.len or rule.middles.len != record.bands
                cells != cells_for(record.bands, record.places, record.options.len)
            raise AskingError.Setting if:
                rule.sweeps == 0 or not (rule.pull > 0.0)
                any place in record.options where place < 0 or place >= record.places.i64()
                any way in 0..<record.ways.len / 2 where record.ways[2 * way] < 0 or record.ways[2 * way] >= record.options.len.i64() or record.ways[2 * way + 1] < 0 or record.ways[2 * way + 1] >= record.places.i64()
                any charge in rule.charges where not share(charge)
                any price in rule.prices where not (price >= 0.0)
                any number in record.counts where not count(number)
                any number in record.answers where not count(number)

        # The places with options, each after those its options lead to as far as none leads back.
        def settled_order(record: AskingRecord, order: Order) -> darray[i64] can[Abort.Panic, Memory.Allocate]:
            for option in record.options |settled: mutable darray[i64] = [], path: mutable darray[i64] = [], met: mutable darray[bool] = [false for _ in 0..<record.places], ahead: mutable darray[i64] = [order.way_starts[order.option_starts[place]] for place in 0..<record.places]| -> settled:
                if not met[option]:
                    met[option] <- true
                    path.push(option)
                while path.count > 0 |settled, path, met, ahead|:
                    place = path[path.count - 1]
                    if ahead[place] == order.way_starts[order.option_starts[place + 1]]:
                        settled.push(place)
                        _ = path.pop()
                    else:
                        later = record.ways[2 * order.ways[ahead[place]] + 1]
                        ahead[place] <- ahead[place] + 1
                        if not met[later] and order.option_starts[later] < order.option_starts[later + 1]:
                            met[later] <- true
                            path.push(later)

        # Whether some way leads to a place no earlier in SETTLED than the one it starts from.
        def leads_back(record: AskingRecord, settled: view[i64]) -> bool can[Abort.Panic, Memory.Allocate]:
            ranks: darray[i64] = for rank, place in settled.enumerate() |ranks: mutable darray[i64] = [-1 for _ in 0..<record.places]| -> ranks:
                ranks[place] <- rank.i64()
            any way in 0..<record.ways.len / 2 where ranks[record.ways[2 * way + 1]] >= ranks[record.options[record.ways[2 * way]]]

        # How often each option was taken in each band.
        def seen(record: AskingRecord) -> darray[f64] can[Abort.Panic, Memory.Allocate]:
            for way in 0..<record.ways.len / 2 |seen: mutable darray[f64] = [0.0 for _ in 0..<record.options.len * record.bands]| -> seen:
                for band in 0..<record.bands |seen|:
                    cell = record.ways[2 * way].usize() * record.bands + band
                    seen[cell] <- seen[cell] + row_total(record, way, band)

        def row_total(record: AskingRecord, way: usize, band: usize) -> f64 can[Abort.Panic]:
            first = (way * record.bands + band) * record.bands
            (total + number for number in record.counts[first:first + record.bands] with total: f64 = 0.0)

        # The counts as shares of what each option's band saw.
        def shares(record: AskingRecord, seen: view[f64]) -> darray[f64] can[Abort.Panic, Memory.Allocate]:
            square = record.bands * record.bands
            [record.counts[cell] / at_least_one(seen[record.ways[2 * (cell / square)].usize() * record.bands + cell % square / record.bands]) for cell in 0..<record.counts.len]

        def at_least_one(value: f64) -> f64:
            value if value > 1.0 else 1.0

        # The mean, over where the option at RANK led from BAND, of what is HAD there, or of its square.
        def expected(record: AskingRecord, prepared: Prepared&, rank: usize, band: usize, had: view[f64], square: bool) -> f64 can[Abort.Panic]:
            for place in prepared.order.way_starts[rank]..<prepared.order.way_starts[rank + 1] |sum: mutable f64 = 0.0| -> sum:
                sum +=
                    row, there =
                        way = prepared.order.ways[place].usize()
                        (row_of(prepared.shares[:], way * record.bands + band, record.bands), row_of(had, record.ways[2 * way + 1].usize(), record.bands))
                    (total + row[index] * (there[index] * there[index] if square else there[index]) for index in 0..<record.bands with total: f64 = 0.0)

        def row_of(values: view[f64], index: usize, width: usize) -> view[f64] can[Abort.Panic]:
            values[index * width:(index + 1) * width]

        # What each option is worth, and at each place what the rule has there, swept until nothing moves. In the
        # first pass the rule takes the best of the options and the answer and TAKEN keeps which. The second gives
        # what following those choices is paid. LEFT is each option's share after its charge.
        def swept(record: AskingRecord, prepared: Prepared&, left: view[f64], choosing: bool, taken: mutable view[i64], rows: mutable view[f64]) -> darray[f64] can[Abort.Panic, Memory.Allocate]:
            for sweep in 0..<prepared.sweeps |had: mutable darray[f64] = prepared.leaves.clone(), taken, rows| -> had:
                moved = |had, taken, rows|
                    for place in prepared.settled |moved: mutable f64 = 0.0, had, taken, rows| -> moved:
                        for rank in prepared.order.option_starts[place]..<prepared.order.option_starts[place + 1] |rows|:
                            option = prepared.order.options[rank].usize()
                            for band in 0..<record.bands |rows|:
                                cell = option * record.bands + band
                                rows[cell] <- left[option] * expected(record, prepared, rank.usize(), band, had[:], false) if prepared.seen[cell] > 0.0 else 0.0 / 0.0 if choosing else 0.0
                        for band in 0..<record.bands |moved, had, taken|:
                            cell = place.usize() * record.bands + band
                            taken[cell] <- best_option(record, prepared, place.usize(), band, rows) if choosing else taken[cell]
                            next = prepared.leaves[cell] if taken[cell] < 0 else rows[taken[cell].usize() * record.bands + band]
                            moved <- larger(moved, fabs(next - had[cell]))
                            had[cell] <- next
                break if moved <= Within and sweep > 0

        def larger(left: f64, right: f64) -> f64:
            right if right > left else left

        # The option worth most where it is worth more than answering, the first of equals, or -1.
        def best_option(record: AskingRecord, prepared: Prepared&, place: usize, band: usize, rows: view[f64]) -> i64 can[Abort.Panic]:
            for rank in prepared.order.option_starts[place]..<prepared.order.option_starts[place + 1] |best: mutable i64 = -1| -> best:
                held = prepared.leaves[place * record.bands + band] if best < 0 else rows[best.usize() * record.bands + band]
                best <- prepared.order.options[rank] if rows[prepared.order.options[rank].usize() * record.bands + band] > held else best

        # The squared standard error of each option's worth, written after the worths and what is paid. With few
        # counts the scatter is pulled toward the widest there is.
        def widths(record: AskingRecord, prepared: Prepared&, pull: f64, left: view[f64], had: view[f64], cells: mutable view[f64]) -> void can[Abort.Panic]:
            for rank, option in prepared.order.options.enumerate() |cells|:
                for band in 0..<record.bands |cells|:
                    cell = option.usize() * record.bands + band
                    cells[2 * record.options.len * record.bands + cell] <-
                        spread, among =
                            mean = 0.0 if cells[cell] != cells[cell] else cells[cell]
                            (larger(left[option] * left[option] * expected(record, prepared, rank, band, had, true) - mean * mean, 0.0), 1.0 if mean > 1.0 else mean)
                        (prepared.seen[cell] * spread + pull * among * (1.0 - among)) / (prepared.seen[cell] + pull) / at_least_one(prepared.seen[cell])

        # What each option is worth to the rule, which weighs the prices too, how widely that scatters, and what the
        # rule takes.
        def weigh(record: AskingRecord, prepared: Prepared&, rule: AskingRule, taken: mutable view[i64], cells: mutable view[f64]) -> void can[Abort.Panic, Memory.Allocate]:
            left: darray[f64] = [larger(0.0, 1.0 - rule.charges[option] - rule.prices[option]) for option in 0..<record.options.len]
            had: darray[f64] = swept(record, prepared, left[:], true, taken, cells[0:record.options.len * record.bands])
            widths(record, prepared, rule.pull, left[:], had[:], cells)

        # What is paid at the charges alone by taking what the rule takes.
        def follow(record: AskingRecord, prepared: Prepared&, rule: AskingRule, taken: mutable view[i64], cells: mutable view[f64]) -> void can[Abort.Panic, Memory.Allocate]:
            left: darray[f64] = [1.0 - charge for charge in rule.charges]
            _ = swept(record, prepared, left[:], false, taken, cells[0:record.options.len * record.bands])

        def prepare(record: AskingRecord, leaves: view[f64], sweeps: usize) -> Prepared can[Abort.Panic, Memory.Allocate]:
            order = ordered(record)
            settled: darray[i64] = settled_order(record, order)
            counted: darray[f64] = seen(record)
            Prepared{
                order: order,
                settled: settled,
                sweeps: sweeps if leads_back(record, settled[:]) else 1,
                seen: counted,
                shares: shares(record, counted[:]),
                leaves: darray[f64](leaves)
            }

        # What answering is had at in each band of each place: the chance, or what was judged pulled toward it.
        def answering(record: AskingRecord, rule: AskingRule, output: mutable view[f64]) -> void can[Abort.Panic]:
            for place in 0..<record.places |output|:
                table = record.answers[2 * place * record.bands:2 * (place + 1) * record.bands]
                judged = any band in 0..<record.bands where table[2 * band] > 0.0
                for band in 0..<record.bands |output|:
                    output[place * record.bands + band] <- (table[2 * band + 1] + rule.pull * rule.middles[band]) / (table[2 * band] + rule.pull) if judged else rule.middles[band]

        struct Standing:
            place: usize
            band: usize
            had: f64

        # How many answers were judged there, and what they were paid. A place may be newer than the valued record.
        def judged(valued: ValuedRecord, place: usize, band: usize) -> (given: f64, paid: f64) can[Abort.Panic]:
            cell = 2 * (place * valued.bands + band)
            (valued.answers[cell], valued.answers[cell + 1]) if cell < valued.answers.len else (0.0, 0.0)

        # What an option is worth where the inquiry stands. One worth no more than answering in its band is never
        # worth more than the answer in hand.
        def worth_at(valued: ValuedRecord, standing: Standing, option: i64) -> f64 can[Abort.Panic]:
            worth = valued.cells[(valued.places + option.usize()) * valued.bands + standing.band]
            standing.had if worth <= valued.cells[standing.place * valued.bands + standing.band] + Within and worth > standing.had else worth

        def largest(standing: Standing, open: view[i64]) -> AskingTaken error[AskingError] can[OptionWorths, Abort.Panic]:
            for index, option in open.enumerate() |best: mutable AskingTaken = AskingTaken{choice: -1, worth: standing.had}| -> best:
                worth = try OptionWorths.worth(index, option)
                best <- AskingTaken{choice: index.i64(), worth: worth} if worth == worth and (best.choice < 0 or worth > best.worth) else best

        def told_apart(valued: ValuedRecord, standing: Standing, open: view[i64], told: f64) -> AskingTaken error[AskingError] can[OptionWorths, Abort.Panic]:
            for index, option in open.enumerate() |held: mutable AskingTaken = AskingTaken{choice: -1, worth: standing.had}, wide: mutable f64 = standing.had * (1.0 - standing.had) / (judged(valued, standing.place, standing.band).given + valued.pull)| -> held:
                worth = try OptionWorths.worth(index, option)
                scatter = try OptionWorths.scatter(option)
                if worth - held.worth > told * sqrt(wide + scatter):
                    held <- AskingTaken{choice: index.i64(), worth: worth}
                    wide <- scatter

        def chosen(valued: ValuedRecord, standing: Standing, open: view[i64], told: f64) -> AskingTaken error[AskingError] can[OptionWorths, Abort.Panic]:
            return try told_apart(valued, standing, open, told) if told >= 0.0
            try largest(standing, open)

        handler static RecordedOptions(valued: ValuedRecord, standing: Standing) for OptionWorths:
            def worth(place: usize, option: i64) -> f64 error[AskingError]:
                worth_at(valued, standing, option)

            def scatter(option: i64) -> f64 error[AskingError]:
                valued.cells[(valued.places + 2 * valued.options + option.usize()) * valued.bands + standing.band]

            def answer() -> f64 error[AskingError]:
                standing.had

        def shaped(valued: ValuedRecord) -> bool:
            valued.cells.len == cells_for(valued.bands, valued.places, valued.options) and valued.answers.len % (2 * valued.bands) == 0

    public:
        # The band a chance falls in.
        def band_of(chance: f64, bands: usize) -> usize error[AskingError]:
            raise AskingError.Setting if not share(chance) or bands == 0
            band = (chance * bands.f64()).usize()
            band if band < bands else bands - 1

        # Count askings that led one way, each from a best chance to another. TABLE is the way's own.
        def note(table: mutable view[f64], bands: usize, before: view[f64], after: view[f64]) -> void error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if table.len != bands * bands or before.len != after.len
            raise AskingError.Setting if (any chance in before where not share(chance)) or (any chance in after where not share(chance))
            for index in 0..<before.len |table|:
                cell = (try band_of(before[index], bands)) * bands + try band_of(after[index], bands)
                table[cell] <- table[cell] + 1.0

        # Count an answer given with the best chance CHANCE and paid the share PAID. TABLE is the place's own.
        def judge(table: mutable view[f64], bands: usize, chance: f64, paid: f64) -> void error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if table.len != 2 * bands
            raise AskingError.Setting if not share(paid)
            band = try band_of(chance, bands)
            table[2 * band] <- table[2 * band] + 1.0
            table[2 * band + 1] <- table[2 * band + 1] + paid

        # How often OPTION was recorded from the band of CHANCE.
        def times(record: AskingRecord, option: i64, chance: f64) -> f64 error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if record.ways.len % 2 != 0 or record.counts.len != record.ways.len / 2 * record.bands * record.bands
            band = try band_of(chance, record.bands)
            (total + row_total(record, way, band) if record.ways[2 * way] == option else total for way in 0..<record.ways.len / 2 with total: f64 = 0.0)

        # How often an inquiry stood at PLACE in the band of CHANCE and asked, or gave an answer that was judged.
        def visits(record: AskingRecord, place: usize, chance: f64) -> f64 error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if record.answers.len != 2 * record.places * record.bands or place >= record.places
            given = record.answers[2 * (place * record.bands + try band_of(chance, record.bands))]
            for option, at in record.options.enumerate() |total: mutable f64 = given| -> total:
                total <- total + (try times(record, option.i64(), chance)) if at == place.i64() else total

        # A valued record has a row of BANDS for each place, what answering there is had at, and then for each option
        # what it is worth to the rule, NaN where it was never recorded, what it is paid at the charges alone, and
        # the squared standard error of its worth.
        def cells_for(bands: usize, places: usize, options: usize) -> usize:
            (places + 3 * options) * bands

        def value(record: AskingRecord, rule: AskingRule, cells: mutable view[f64]) -> void error[AskingError] can[Abort.Panic, Memory.Allocate]:
            try checked(record, rule, cells.len)
            answering(record, rule, cells[0:record.places * record.bands])
            prepared = prepare(record, cells[0:record.places * record.bands], rule.sweeps)
            taken: mutable darray[i64] = [-1 for _ in 0..<record.places * record.bands]
            weigh(record, &prepared, rule, taken[:], cells[record.places * record.bands:])
            follow(record, &prepared, rule, taken[:], cells[(record.places + record.options.len) * record.bands:])

        # The option to set beside the answer (§76.13, §76.23) among OPEN, each a recorded option of PLACE, the plainer
        # first: the one worth most and the first of equals. Given TOLD, not negative, the last one told apart from the
        # one held before it by that many standard errors, the answer first. STATED is CHANCE as it is read.
        def offer(valued: ValuedRecord, place: usize, chance: f64, stated: f64, open: view[i64], told: f64) -> AskingTaken error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if not shaped(valued)
            raise AskingError.Setting if (open.len > 0 and place >= valued.places) or (any option in open where option < 0 or option >= valued.options.i64())
            standing = Standing{place: place, band: try band_of(chance, valued.bands), had: try answer(valued, place, chance, stated)}
            can OptionWorths with RecordedOptions(valued, standing):
                return try chosen(valued, standing, open, told)

        # The same where `OptionWorths` says what the options are worth. An option below 0 was not recorded.
        def offer_by(valued: ValuedRecord, place: usize, chance: f64, open: view[i64], told: f64) -> AskingTaken error[AskingError] can[OptionWorths, Abort.Panic]:
            raise AskingError.Shape if not shaped(valued)
            had: f64 = (try OptionWorths.answer()) if told >= 0.0 else 0.0
            try chosen(valued, Standing{place: place, band: try band_of(chance, valued.bands), had: had}, open, told)

        # What a recorded option is worth where `OptionWorths` says what answering is had at, which it is asked only where that counts.
        def worth_by(valued: ValuedRecord, place: usize, chance: f64, option: i64) -> f64 error[AskingError] can[OptionWorths, Abort.Panic]:
            raise AskingError.Shape if not shaped(valued)
            raise AskingError.Setting if place >= valued.places or option < 0 or option >= valued.options.i64()
            worth, leaf =
                band: usize = try band_of(chance, valued.bands)
                (valued.cells[(valued.places + option.usize()) * valued.bands + band], valued.cells[place * valued.bands + band])
            return worth if not (worth <= leaf + Within)
            answered: f64 = try OptionWorths.answer()
            answered if worth > answered else worth

        # The squared standard error of what a recorded option is worth to one who stands in the band of a chance.
        def scatter(valued: ValuedRecord, chance: f64, option: i64) -> f64 error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if not shaped(valued)
            raise AskingError.Unrecorded if option < 0 or option >= valued.options.i64()
            valued.cells[(valued.places + 2 * valued.options + option.usize()) * valued.bands + try band_of(chance, valued.bands)]

        # What is had by one who takes an option where it is worth more than answering, or -1 for none: what a recorded one is
        # paid at the charges alone, or what answering is had at.
        def following(valued: ValuedRecord, chance: f64, option: i64, worth: f64, answered: f64) -> f64 error[AskingError] can[Abort.Panic]:
            return answered if option == -1 or worth <= answered
            raise AskingError.Unrecorded if option < 0 or option >= valued.options.i64()
            valued.cells[(valued.places + valued.options + option.usize()) * valued.bands + try band_of(chance, valued.bands)]

        # What the rule has at PLACE where all its options are OPEN: answering, or what the option it takes is paid at
        # the charges alone.
        def had(valued: ValuedRecord, place: usize, chance: f64, stated: f64, open: view[i64], told: f64) -> f64 error[AskingError] can[Abort.Panic]:
            taken = try offer(valued, place, chance, stated, open, told)
            try following(valued, chance, open[taken.choice] if taken.choice >= 0 else -1, taken.worth, try answer(valued, place, chance, stated))

        # What answering at PLACE is had at: the chance as read, or what answers judged there were paid pulled toward it.
        def answer(valued: ValuedRecord, place: usize, chance: f64, stated: f64) -> f64 error[AskingError] can[Abort.Panic]:
            raise AskingError.Setting if not share(stated)
            given, paid = judged(valued, place, try band_of(chance, valued.bands))
            (paid + valued.pull * stated) / (given + valued.pull)
