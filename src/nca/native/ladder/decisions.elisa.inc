# What an expert's output is asked to decide (THEORY §20.1), and the shares and risks of its entries, for rows of log
# weights in the classes' own order.
include "std:collections.elisa"
include "../decoding_parts/calibration.elisa.inc"
include "../evidence/calibration.elisa.inc"

# The classes of one entry after another, and how many each entry has. Without entries every class is one of its own.
struct AskedDecision:
    classes: view[i64]
    sizes: view[i64]

struct ResolvedDecision:
    columns: darray[i64]
    groups: darray[i64]
    entries: usize

# Rows of WIDTH numbers, one after another.
struct LogRows[T]:
    values: view[T]
    width: usize

# The shares that a row gives all its columns under a temperature. NARROW ones are rounded to 32 bits.
struct RowReading:
    temperature: f64
    narrow: bool

# What chooses a row's entry by its first largest number: weights that are given for every column of every row, or what
# is read of the row itself.
enum RowChoice:
    Weights(view[f64])
    Reading(RowReading)

error RungError:
    # The arrays do not belong together.
    Shape
    # The entries are no partition of distinct classes from nought.
    Partition
    # A class lies beyond the rows.
    Column
    # A temperature is not positive and finite.
    Temperature
    # A row has no finite log weight, or what is none.
    Mass
    # A weight that decides is not a finite number from nought.
    Weight
    # What an expert said is no weights: they are finite, not negative, and not all nought.
    Output
    # A known class is none of the output's.
    Label
    # No observation is known whose class the decision ranges over.
    Unmatched

module AskedDecisions:
    private:
        def ascending(left: i64, right: i64) -> bool:
            left < right

        def distinct(classes: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            sorted: mutable darray[i64] = classes.clone()
            sort[i64](sorted, ascending)
            not (any place in 1..<sorted.count where sorted[place] == sorted[place - 1])

        def every(width: usize) -> darray[i64] can[Memory.Allocate]:
            [place.i64() for place in 0..<width]

        # The entry of each class listed.
        def groups(sizes: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for entry, size in sizes.enumerate() |groups: darray[i64] = []| -> groups:
                groups.extend([entry.i64() for _ in 0..<size])

    public:
        def whole(decision: AskedDecision) -> bool:
            decision.sizes.len == 0

        # Whether the sizes account for all the classes.
        def is_laid_out(decision: AskedDecision) -> bool can[Abort.Panic]:
            return false if any size in decision.sizes where size < 0 or size > decision.classes.len.i64()
            (total + size for size in decision.sizes with total: i64 = 0) == decision.classes.len.i64()

        def is_partition(decision: AskedDecision) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if not is_laid_out(decision) or any size in decision.sizes where size == 0
            not (any class in decision.classes where class < 0) and distinct(decision.classes)

        def resolved(decision: AskedDecision, width: usize) -> ResolvedDecision error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if width == 0
            raise RungError.Partition if not is_partition(decision)
            return ResolvedDecision{columns: every(width), groups: every(width), entries: width} if whole(decision)
            raise RungError.Column if any class in decision.classes where class >= width.i64()
            ResolvedDecision{columns: decision.classes.clone(), groups: groups(decision.sizes), entries: decision.sizes.len}

module DecidedRows:
    private:
        # The log weight of what has no weight.
        const Nothing: f64 = -1.0e999

        def positive(temperature: f64) -> bool:
            temperature > 0.0 and temperature - temperature == 0.0

        # The columns a decision ranges over, of one row.
        def gathered[T](row: view[T], columns: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [row[column].f64() for column in columns]

        # The same into ROOM, with the largest of them.
        def gather[T](row: view[T], columns: view[i64], room: mutable view[f64]) -> f64 error[RungError] can[Abort.Panic]:
            for place, column in columns.enumerate() |room|:
                room[place] <- row[column].f64()
            try largest[f64](room)

        # The first largest of some numbers and its place, where there is one above nothing.
        def first_largest[T](values: view[T], columns: view[i64]) -> (place: i64, value: f64) can[Abort.Panic]:
            for place, column in columns.enumerate() |best: i64 = 0, most: f64 = Nothing| -> (best, most):
                value: f64 = values[column].f64()
                best <- place.i64() if value > most else best
                most <- value if value > most else most

        def largest[T](logs: view[T]) -> f64 error[RungError] can[Abort.Panic]:
            found, sound =
                for number in logs |found: f64 = Nothing, sound: bool = true| -> (found, sound):
                    value: f64 = number.f64()
                    found <- value if value > found else found
                    sound <- sound and value < -Nothing
            raise RungError.Mass if not sound or found == Nothing
            found

        # Whether the largest log weight has a larger share than those of the columns EARLIER. Rounding can make two that
        # are close the same, and can leave nothing of shares that are far below the row's PEAK.
        def is_plain[T](row: view[T], earlier: view[i64], most: f64, peak: f64, temperature: f64) -> bool can[Abort.Panic]:
            Temperature::difference(most, peak, temperature) > -50.0 and not (any column in earlier where Temperature::difference(row[column].f64(), most, temperature) > -0.00001)

        # Every column's share of a row under a temperature.
        def shares_of(logs: view[f64], temperature: f64) -> darray[f64] error[RungError] can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] =
                peak: f64 = try largest[f64](logs)
                [exp(Temperature::difference(value, peak, temperature)) for value in logs]
            total: f64 = (sum + weight for weight in weights with sum: f64 = 0.0)
            [weight / total for weight in weights]

        # The weights that the shares of a decision's columns are proportional to, the largest being one.
        def weigh[T](row: view[T], columns: view[i64], temperature: f64, room: mutable view[f64]) -> void error[RungError] can[Abort.Panic]:
            peak: f64 = try gather[T](row, columns, room)
            for place in 0..<room.len |room|:
                room[place] <- 1.0 if room[place] == peak else exp(Temperature::difference(room[place], peak, temperature))

        # What a row gives the columns outside a group.
        def outside_share[T](row: view[T], decision: ResolvedDecision&, group: i64, temperature: f64, room: mutable view[f64]) -> f64 error[RungError] can[Abort.Panic]:
            try weigh[T](row, decision.columns[:], temperature, room)
            total, outside =
                for place, weight in room.enumerate() |total: f64 = 0.0, outside: f64 = 0.0| -> (total, outside):
                    total += weight
                    outside += weight if decision.groups[place] != group else 0.0
            outside / total

        # The same where that comes to nought: as much as can be told of it, and more than nought if any of it is possible.
        def faint_share[T](row: view[T], decision: ResolvedDecision&, group: i64, temperature: f64, room: mutable view[f64]) -> f64 error[RungError] can[Abort.Panic]:
            wrong: (probability: f64, possible: bool) = |room|
                peak: f64 = try gather[T](row, decision.columns[:], room)
                Temperature::outside_group(room, decision.groups[:], group, temperature, peak)
            nextafter(0.0, 1.0) if wrong.possible and wrong.probability == 0.0 else wrong.probability

        # Every column's share of its own group, also where the group has next to nothing of the row.
        def shares_within(logs: view[f64], decision: ResolvedDecision&, temperature: f64) -> darray[f64] error[RungError] can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] =
                peaks: darray[f64] =
                    for place, value in logs.enumerate() |peaks: darray[f64] = [Nothing for _ in 0..<decision.entries]| -> peaks:
                        group: i64 = decision.groups[place]
                        peaks[group] <- value if value > peaks[group] else peaks[group]
                [0.0 if value == Nothing else exp(Temperature::difference(value, peaks[decision.groups[place]], temperature)) for place, value in logs.enumerate()]
            totals: darray[f64] = summed(weights[:], decision)
            [0.0 if weight == 0.0 else weight / totals[decision.groups[place]] for place, weight in weights.enumerate()]

        def summed(shares: view[f64], decision: ResolvedDecision&) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            for place, share in shares.enumerate() |sums: darray[f64] = [0.0 for _ in 0..<decision.entries]| -> sums:
                sums[decision.groups[place]] <- sums[decision.groups[place]] + share

        # How a weighted sum of one row's entries changes with each column's log weight.
        def slopes(logs: view[f64], decision: ResolvedDecision&, temperature: f64, wanted: view[f64], logarithmic: bool) -> darray[f64] error[RungError] can[Memory.Allocate, Abort.Panic]:
            shares: darray[f64] = try shares_of(logs, temperature)
            if logarithmic:
                within: darray[f64] = try shares_within(logs, decision, temperature)
                total: f64 = (sum + wish for wish in wanted with sum: f64 = 0.0)
                [(wanted[decision.groups[place]] * within[place] - share * total) / temperature for place, share in shares.enumerate()]
            else:
                mean: f64 = (sum + share * wanted[decision.groups[place]] for place, share in shares.enumerate() with sum: f64 = 0.0)
                [share * (wanted[decision.groups[place]] - mean) / temperature for place, share in shares.enumerate()]

        def risk_slopes(logs: view[f64], decision: ResolvedDecision&, top: i64, temperature: f64, wanted: f64) -> darray[f64] error[RungError] can[Memory.Allocate, Abort.Panic]:
            shares: darray[f64] = try shares_of(logs, temperature)
            chosen: i64 = decision.groups[top]
            risk: f64 = (sum + (share if decision.groups[place] != chosen else 0.0) for place, share in shares.enumerate() with sum: f64 = 0.0)
            [wanted * share * ((1.0 if decision.groups[place] != chosen else 0.0) - risk) / temperature for place, share in shares.enumerate()]

        def checked[T](rows: LogRows[T], temperature: f64) -> void error[RungError]:
            raise RungError.Shape if rows.width == 0 or rows.values.len % rows.width != 0
            raise RungError.Temperature if not positive(temperature)

        def spread(slopes: view[f64], columns: view[i64], output: mutable view[f64]) -> void can[Abort.Panic]:
            for place, column in columns.enumerate() |output|:
                output[column] <- slopes[place]

        def failed(reason: TemperatureError) -> RungError:
            match reason:
                TemperatureError.Shape: RungError.Shape
                TemperatureError.Label: RungError.Column
                TemperatureError.Numeric: RungError.Mass

    public:
        # The logarithms of what an expert gave as weights. Nought counts as the least positive number.
        def observed(weights: view[f64], logs: mutable view[f64]) -> void error[RungError] can[Abort.Panic]:
            catch Calibration::logs(weights, logs):
                _: return
                error reason: raise (RungError.Shape if reason == CalibrationError.Shape else RungError.Output)

        # The chances of the decision's entries in each row, or their logarithms.
        def shares[T](rows: LogRows[T], decision: AskedDecision, temperature: f64, logarithmic: bool, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            try checked[T](rows, temperature)
            found: ResolvedDecision = try AskedDecisions::resolved(decision, rows.width)
            raise RungError.Shape if output.len != rows.values.len / rows.width * found.entries
            catch Temperature::selected_into(rows.values, rows.width, found.columns[:], found.groups[:], output, found.entries.i64(), temperature, logarithmic):
                _: return
                error reason: raise failed(reason)

        # As above, in half the width: only the completed sums are rounded.
        def narrow_shares(rows: LogRows[f32], decision: AskedDecision, temperature: f64, output: mutable view[f32]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            try checked[f32](rows, temperature)
            found: ResolvedDecision = try AskedDecisions::resolved(decision, rows.width)
            raise RungError.Shape if output.len != rows.values.len / rows.width * found.entries
            catch Temperature::probabilities_f32_into(rows.values, rows.width, found.columns[:], found.groups[:], output, found.entries.i64(), temperature):
                _: return
                error reason: raise failed(reason)

        # The place among COLUMNS of a row's first largest weight.
        def top(weights: view[f64], columns: view[i64]) -> i64 error[RungError] can[Abort.Panic]:
            raise RungError.Weight if any column in columns where not (weights[column] >= 0.0 and weights[column] < -Nothing)
            first_largest[f64](weights, columns).place

        # The same for whole numbers, taken as unsigned where UNSIGNED says so.
        def whole_top(weights: view[i64], unsigned: bool, columns: view[i64]) -> i64 error[RungError] can[Abort.Panic]:
            raise RungError.Weight if not unsigned and any column in columns where weights[column] < 0
            (place.i64() if exceeds(weights[column], weights[columns[best]], unsigned) else best for place, column in columns.enumerate() with best: i64 = 0)

        # The place among COLUMNS of the first largest share of a row's reading.
        def read_top[T](row: view[T], columns: view[i64], reading: RowReading) -> i64 error[RungError] can[Memory.Allocate, Abort.Panic]:
            best, plain =
                peak: f64 = try largest[T](row)
                best: (place: i64, value: f64) = first_largest[T](row, columns)
                (best.place, is_plain[T](row, columns[0:best.place], best.value, peak, reading.temperature))
            return best if plain
            shares: darray[f64] =
                logs: darray[f64] = [value.f64() for value in row]
                [share.f32().f64() if reading.narrow else share for share in try shares_of(logs[:], reading.temperature)]
            try top(shares[:], columns)

        # The chance that a row's class lies outside the entry of the column TOP. ROOM holds the decision's columns.
        def risk[T](row: view[T], decision: ResolvedDecision&, top: i64, temperature: f64, room: mutable view[f64]) -> f64 error[RungError] can[Memory.Allocate, Abort.Panic]:
            share: f64 = try outside_share[T](row, decision, decision.groups[top], temperature, room)
            share if share != 0.0 else try faint_share[T](row, decision, decision.groups[top], temperature, room)

        # The risk of one row, deciding by its first largest weight.
        def row_risk(logs: view[f64], weights: view[f64], decision: AskedDecision, temperature: f64) -> f64 error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if logs.len != weights.len
            try checked[f64](LogRows[f64]{values: logs, width: logs.len}, temperature)
            found: ResolvedDecision = try AskedDecisions::resolved(decision, logs.len)
            room: mutable darray[f64] = [0.0 for _ in found.columns]
            try risk[f64](logs, &found, try top(weights, found.columns[:]), temperature, room[:])

        # Each row's risk.
        def risks[T](rows: LogRows[T], choice: RowChoice, decision: AskedDecision, temperature: f64, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            try checked[T](rows, temperature)
            raise RungError.Shape if output.len != rows.values.len / rows.width
            match choice:
                RowChoice.Weights(weights):
                    raise RungError.Shape if weights.len != rows.values.len
                RowChoice.Reading(reading):
                    raise RungError.Temperature if not positive(reading.temperature)
            found: ResolvedDecision = try AskedDecisions::resolved(decision, rows.width)
            for row in 0..<output.len |output, room: mutable darray[f64] = [0.0 for _ in found.columns]|:
                logs: view[T] = rows.values[row * rows.width:(row + 1) * rows.width]
                chosen: i64 =
                    match choice:
                        RowChoice.Weights(weights): try top(weights[row * rows.width:(row + 1) * rows.width], found.columns[:])
                        RowChoice.Reading(reading): try read_top[T](logs, found.columns[:], reading)
                output[row] <- try risk[T](logs, &found, chosen, temperature, room[:])

        # Weights of nought and one, with the one at each row's first largest whole number among the decision's classes.
        def marks(weights: view[i64], width: usize, unsigned: bool, decision: AskedDecision, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if width == 0 or weights.len % width != 0 or output.len != weights.len
            found: ResolvedDecision = try AskedDecisions::resolved(decision, width)
            for place in 0..<output.len |output|:
                output[place] <- 0.0
            for row in 0..<weights.len / width |output|:
                chosen: i64 = try whole_top(weights[row * width:(row + 1) * width], unsigned, found.columns[:])
                output[row * width + found.columns[chosen].usize()] <- 1.0

        # Whole log weights as numbers below the largest among the decision's classes, which loses no difference there.
        # Other classes get none.
        def shifted(values: view[i64], width: usize, unsigned: bool, decision: AskedDecision, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if width == 0 or values.len % width != 0 or output.len != values.len
            found: ResolvedDecision = try AskedDecisions::resolved(decision, width)
            for row in 0..<values.len / width |output|:
                peak: i64 = (values[row * width + column.usize()] if exceeds(values[row * width + column.usize()], peak, unsigned) else peak for column in found.columns with peak: i64 = values[row * width + found.columns[0].usize()])
                for place in row * width..<(row + 1) * width |output|:
                    output[place] <- Nothing
                for column in found.columns |output|:
                    output[row * width + column.usize()] <- shifted_integer(values[row * width + column.usize()], peak, unsigned)

        # What a change of each log weight does to a sum of the shares that WANTED weighs.
        def shares_back(rows: LogRows[f64], decision: AskedDecision, temperature: f64, wanted: view[f64], logarithmic: bool, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            try checked[f64](rows, temperature)
            found: ResolvedDecision = try AskedDecisions::resolved(decision, rows.width)
            raise RungError.Shape if output.len != rows.values.len or wanted.len != rows.values.len / rows.width * found.entries
            for place in 0..<output.len |output|:
                output[place] <- 0.0
            for row in 0..<rows.values.len / rows.width |output|:
                changes: darray[f64] =
                    logs: darray[f64] = gathered[f64](rows.values[row * rows.width:(row + 1) * rows.width], found.columns[:])
                    try slopes(logs[:], &found, temperature, wanted[row * found.entries:(row + 1) * found.entries], logarithmic)
                spread(changes[:], found.columns[:], output[row * rows.width:(row + 1) * rows.width])

        # The same for the rows' risks, deciding as `risks` does.
        def risks_back(rows: LogRows[f64], weights: view[f64], decision: AskedDecision, temperature: f64, wanted: view[f64], output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            try checked[f64](rows, temperature)
            raise RungError.Shape if output.len != rows.values.len or weights.len != rows.values.len or wanted.len != rows.values.len / rows.width
            found: ResolvedDecision = try AskedDecisions::resolved(decision, rows.width)
            for place in 0..<output.len |output|:
                output[place] <- 0.0
            for row, wish in wanted.enumerate() |output|:
                changes: darray[f64] =
                    chosen: i64 = try top(weights[row * rows.width:(row + 1) * rows.width], found.columns[:])
                    logs: darray[f64] = gathered[f64](rows.values[row * rows.width:(row + 1) * rows.width], found.columns[:])
                    try risk_slopes(logs[:], &found, chosen, temperature, wish)
                spread(changes[:], found.columns[:], output[row * rows.width:(row + 1) * rows.width])
