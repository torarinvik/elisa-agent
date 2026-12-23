# What an expert's output is asked to decide (THEORY §20.1), and the shares and risks of its entries, for rows of log
# weights in the classes' own order.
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
            sorted: darray[i64] = classes.clone()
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
        def positive(temperature: f64) -> bool:
            temperature > 0.0 and temperature - temperature == 0.0

        # The columns a decision ranges over, of one row.
        def gathered[T](row: view[T], columns: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [row[column].f64() for column in columns]

        def largest(logs: view[f64]) -> f64 error[RungError] can[Abort.Panic]:
            raise RungError.Mass if any value in logs where value != value or value == -log(0.0)
            found: f64 = (value if value > found else found for value in logs with found: f64 = log(0.0))
            raise RungError.Mass if found == log(0.0)
            found

        # Every column's share of a row under a temperature.
        def shares_of(logs: view[f64], temperature: f64) -> darray[f64] error[RungError] can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] =
                peak: f64 = try largest(logs)
                [exp(Temperature::difference(value, peak, temperature)) for value in logs]
            total: f64 = (sum + weight for weight in weights with sum: f64 = 0.0)
            [weight / total for weight in weights]

        # Every column's share of its own group, also where the group has next to nothing of the row.
        def shares_within(logs: view[f64], decision: ResolvedDecision&, temperature: f64) -> darray[f64] error[RungError] can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] =
                peaks: darray[f64] =
                    for place, value in logs.enumerate() |peaks: darray[f64] = [log(0.0) for _ in 0..<decision.entries]| -> peaks:
                        group: i64 = decision.groups[place]
                        peaks[group] <- value if value > peaks[group] else peaks[group]
                [0.0 if value == log(0.0) else exp(Temperature::difference(value, peaks[decision.groups[place]], temperature)) for place, value in logs.enumerate()]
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
            raise RungError.Weight if any column in columns where not (weights[column] >= 0.0 and weights[column] - weights[column] == 0.0)
            (place.i64() if weights[column] > weights[columns[best]] else best for place, column in columns.enumerate() with best: i64 = 0)

        # The same for whole numbers, taken as unsigned where UNSIGNED says so.
        def whole_top(weights: view[i64], unsigned: bool, columns: view[i64]) -> i64 error[RungError] can[Abort.Panic]:
            raise RungError.Weight if not unsigned and any column in columns where weights[column] < 0
            (place.i64() if exceeds(weights[column], weights[columns[best]], unsigned) else best for place, column in columns.enumerate() with best: i64 = 0)

        # The chance that a row's class lies outside the entry of the column TOP.
        def risk[T](row: view[T], decision: ResolvedDecision&, top: i64, temperature: f64) -> f64 error[RungError] can[Memory.Allocate, Abort.Panic]:
            wrong: (probability: f64, possible: bool) =
                logs: darray[f64] = gathered[T](row, decision.columns[:])
                Temperature::outside_group(logs[:], decision.groups[:], decision.groups[top], temperature, try largest(logs[:]))
            # A possible mistake stays distinct from certain success.
            nextafter(0.0, 1.0) if wrong.possible and wrong.probability == 0.0 else wrong.probability

        # The risk of one row, deciding by its first largest weight.
        def row_risk(logs: view[f64], weights: view[f64], decision: AskedDecision, temperature: f64) -> f64 error[RungError] can[Memory.Allocate, Abort.Panic]:
            raise RungError.Shape if logs.len != weights.len
            try checked[f64](LogRows[f64]{values: logs, width: logs.len}, temperature)
            found: ResolvedDecision = try AskedDecisions::resolved(decision, logs.len)
            try risk[f64](logs, &found, try top(weights, found.columns[:]), temperature)

        # Each row's risk, deciding by its first largest weight.
        def risks[T](rows: LogRows[T], weights: view[f64], decision: AskedDecision, temperature: f64, output: mutable view[f64]) -> void error[RungError] can[Memory.Allocate, Abort.Panic]:
            try checked[T](rows, temperature)
            raise RungError.Shape if weights.len != rows.values.len or output.len != rows.values.len / rows.width
            found: ResolvedDecision = try AskedDecisions::resolved(decision, rows.width)
            for row in 0..<output.len |output|:
                output[row] <-
                    chosen: i64 = try top(weights[row * rows.width:(row + 1) * rows.width], found.columns[:])
                    try risk[T](rows.values[row * rows.width:(row + 1) * rows.width], &found, chosen, temperature)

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
                    output[place] <- log(0.0)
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
