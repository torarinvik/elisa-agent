include "estimation/temperature.elisa"

# Why a row of logits cannot be shifted: the rows do not tile the storage, the
# temperature is not a positive finite number, or a row has no positive mass.
error LogitRowError:
    InvalidShape
    InvalidTemperature
    NoPositiveMass

def rows_tile(count: usize, output: usize, width: i64) -> void error[LogitRowError]:
    raise LogitRowError.InvalidShape if width <= 0 or count == 0 or output != count or count.i64() % width != 0

# The largest weight of a row, which must hold some positive mass and nothing beyond it.
def largest_logit(row: view[f64]) -> f64 error[LogitRowError] can[Abort.Panic]:
    maximum: f64 =
        for value in row |maximum: f64 = UNREACHABLE| -> maximum:
            raise LogitRowError.NoPositiveMass if value != value or value == -UNREACHABLE
            maximum <- value if value > maximum else maximum
    raise LogitRowError.NoPositiveMass if maximum == UNREACHABLE
    maximum

# Scale finite-or-negative-infinite rows into caller-owned binary64 storage.
def scaled_logit_rows_into(values: view[f64], output: mutable view[f64], width: i64, temperature: f64) -> void error[LogitRowError] can[Abort.Panic]:
    try rows_tile(values.len, output.len, width)
    raise LogitRowError.InvalidTemperature if temperature <= 0.0 or not finite(temperature)
    for row in 0..<(values.len.i64() / width) |output|:
        maximum: f64 = try largest_logit(values[row * width:(row + 1) * width])
        for place in row * width..<(row + 1) * width |output|:
            output[place] <- Temperature::difference(values[place], maximum, temperature)

# Whether one integer exceeds another, both taken as unsigned where UNSIGNED says so.
@inline(always)
def exceeds(value: i64, other: i64, unsigned: bool) -> bool:
    (value < 0 and other >= 0) or ((value < 0) == (other < 0) and value > other) if unsigned else value > other

# How far below a row's largest integer another one lies, as a binary64 number that is zero or negative.
@inline(always)
def shifted_integer(value: i64, maximum: i64, unsigned: bool) -> f64:
    minimum: i64 = -9223372036854775807 - 1
    if unsigned and maximum < 0 and value >= 0:
        0.0 - ((maximum - minimum).f64() + (9223372036854775807 - value).f64() + 1.0)
    elif not unsigned and maximum > 0 and value < minimum + maximum:
        value.f64() - maximum.f64()
    else:
        (value - maximum).f64()

# Shift integer logits by their maximum before converting to binary64.
# Unsigned inputs are passed as their bitwise-identical signed representation.
def shifted_integer_rows_into(values: view[i64], output: mutable view[f64], width: i64, unsigned: bool) -> void error[LogitRowError] can[Abort.Panic]:
    try rows_tile(values.len, output.len, width)
    for row in 0..<(values.len.i64() / width) |output|:
        maximum: i64 =
            for value in values[row * width:(row + 1) * width] |maximum: i64 = values[row * width]| -> maximum:
                maximum <- value if exceeds(value, maximum, unsigned) else maximum
        for place in row * width..<(row + 1) * width |output|:
            output[place] <- shifted_integer(values[place], maximum, unsigned)

def shifted_integer_logits_into(values: view[i64], output: mutable view[f64], unsigned: bool) -> void error[LogitRowError] can[Abort.Panic]:
    try shifted_integer_rows_into(values, output, values.len.i64(), unsigned)

# Which decision group each label belongs to.
struct ClassGroups:
    classes: view[i64]
    groups: view[i64]
    # The group of every label below the width, or -1; missing where there are so few classes that a search is cheaper.
    table: darray[i64]

module CalibrationSubset:
    private:
        # The group of a label, or -1.
        @inline(always)
        def group_of(known: ClassGroups&, label: i64) -> i64 can[Abort.Panic]:
            if known.table.count > 0:
                known.table[label] if label >= 0 and label < known.table.count.i64() else -1
            else:
                column: i64 = Rows::column_of(known.classes, label)
                known.groups[column] if column >= 0 else -1

        # Null where a class or a group does not exist or a class comes twice.
        def prepared(labels: usize, classes: view[i64], groups: view[i64], width: i64, entries: i64) -> ClassGroups? can[Memory.Allocate, Abort.Panic]:
            return null if (any index in classes where index < 0 or index >= width) or any group in groups where group < 0 or group >= entries
            if width > 4096 and classes.len <= 16 and labels.i64() <= width / (2 * classes.len.i64()):
                return null if any column in 0..<classes.len where Rows::column_of(classes, classes[column]) != column.i64()
                return ClassGroups{classes: classes, groups: groups, table: []}
            for index, column in classes.enumerate() |table: darray[i64] = [-1 for _ in 0..<width]| -> ClassGroups{classes: classes, groups: groups, table: table}:
                return null if table[column] >= 0
                table[column] <- groups[index]

    public:
        # Match held-out labels to decision groups, returning row indices followed by
        # their group labels. A single -1 reports invalid mapping metadata.
        def matched(labels: view[i64], classes: view[i64], groups: view[i64], width: i64, entries: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [-1] if width <= 0 or entries <= 0 or classes.len != groups.len
            return [] if classes.len == 0
            known: ClassGroups = get prepared(labels.len, classes, groups, width, entries) else return [-1]
            rows: darray[i64] = [row.i64() for row, label in labels.enumerate() if group_of(&known, label) >= 0]
            [rows[place] if place < rows.count else group_of(&known, labels[rows[place - rows.count]]) for place in 0..<(2 * rows.count)]

# The loss at each temperature. An empty result requests reference evaluation.
def calibration_loss_grid(logits: view[f64], labels: view[i64], groups: view[i64], entries: i64, temperatures: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    catch (Temperature::losses(logits, labels, groups, entries, temperatures, false) can[Memory.Allocate, Abort.Panic]):
        losses: losses
        error _: []

def calibration_loss_grid_stable(logits: view[f64], labels: view[i64], groups: view[i64], entries: i64, temperatures: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    catch (Temperature::losses(logits, labels, groups, entries, temperatures, true) can[Memory.Allocate, Abort.Panic]):
        losses: losses
        error _: []

module WeightedRisk:
    private:
        # A share of zero that some weight stands behind stays distinguishable from none.
        def visible(share: f64, outside: f64) -> f64:
            nextafter(0.0, 1.0) if share == 0.0 and outside > 0.0 else share

        # All weight over SCALE, and the part of it outside group CHOSEN.
        def summed(weights: view[f64], groups: view[i64], chosen: i64, scale: f64) -> (total: f64, outside: f64) can[Abort.Panic]:
            for index, weight in weights.enumerate() |total: f64 = 0.0, outside: f64 = 0.0| -> (total, outside):
                total += weight / scale
                outside += weight / scale if groups[index] != chosen else 0.0

    public:
        # Risk of a selected entry under nonnegative, not necessarily normalized weights.
        # A negative result signals invalid weights, group ids or a selected index.
        def of_selected(weights: view[f64], groups: view[i64], entries: i64, selected: i64) -> f64 can[Abort.Panic]:
            return -1.0 if weights.len == 0 or weights.len != groups.len or entries <= 0 or selected < -1 or selected >= weights.len.i64()
            return -1.0 if (any weight in weights where weight != weight or weight < 0.0 or weight == -UNREACHABLE) or any group in groups where group < 0 or group >= entries
            largest, top =
                for index, weight in weights.enumerate() |largest: f64 = 0.0, top: i64 = 0| -> (largest, top):
                    largest, top <- (weight, index.i64()) if weight > largest else (largest, top)
            return -1.0 if largest == 0.0
            plain, scaled =
                chosen: i64 = groups[top if selected == -1 else selected]
                plain: (total: f64, outside: f64) = summed(weights, groups, chosen, 1.0)
                (plain, plain if plain.total != -UNREACHABLE else summed(weights, groups, chosen, largest))
            return visible(plain.outside / plain.total, plain.outside) if plain.total != -UNREACHABLE
            visible((plain.outside / largest) / scaled.total if plain.outside != -UNREACHABLE else scaled.outside / scaled.total, plain.outside)

# Batched grouped probabilities or log probabilities in caller-owned storage.
def calibrated_group_rows_into(logits: view[f64], groups: view[i64], output: mutable view[f64], entries: i64, temperature: f64, logarithmic: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
    catch (Temperature::grouped_into(logits, groups, output, entries, temperature, logarithmic) can[Memory.Allocate, Abort.Panic]):
        _: 0
        error _: -1

def calibrated_columns_into(logits: view[f64], width: usize, columns: view[i64], groups: view[i64], output: mutable view[f64], entries: i64, temperature: f64, logarithmic: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
    catch (Temperature::selected_into(logits, width, columns, groups, output, entries, temperature, logarithmic) can[Memory.Allocate, Abort.Panic]):
        _: 0
        error _: -1

def calibrated_columns_f32_into(logits: view[f32], width: usize, columns: view[i64], groups: view[i64], output: mutable view[f64], entries: i64, temperature: f64, logarithmic: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
    catch (Temperature::selected_into(logits, width, columns, groups, output, entries, temperature, logarithmic) can[Memory.Allocate, Abort.Panic]):
        _: 0
        error _: -1

def calibrated_probabilities_f32_into(logits: view[f32], width: usize, columns: view[i64], groups: view[i64], output: mutable view[f32], entries: i64, temperature: f64) -> i64 can[Memory.Allocate, Abort.Panic]:
    catch (Temperature::probabilities_f32_into(logits, width, columns, groups, output, entries, temperature) can[Memory.Allocate, Abort.Panic]):
        _: 0
        error _: -1

def grouped_row(logits: view[f64], groups: view[i64], entries: i64, temperature: f64, logarithmic: bool) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    return [] if logits.len == 0 or groups.len != logits.len or entries <= 0
    result: mutable darray[f64] = [0.0 for _ in 0..<entries]
    return [] if (calibrated_group_rows_into(logits, groups, result[:], entries, temperature, logarithmic) can[Memory.Allocate, Abort.Panic]) != 0
    result

def calibrated_groups(logits: view[f64], groups: view[i64], entries: i64, temperature: f64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    grouped_row(logits, groups, entries, temperature, false) can[Memory.Allocate, Abort.Panic]

def calibrated_log_groups(logits: view[f64], groups: view[i64], entries: i64, temperature: f64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    grouped_row(logits, groups, entries, temperature, true) can[Memory.Allocate, Abort.Panic]

module CalibratedRisk:
    private:
        # The risk that the true class lies outside group CHOSEN.
        def outside(logits: view[f64], groups: view[i64], chosen: i64, temperature: f64, largest: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            probability, possible = Temperature::outside_group(logits, groups, chosen, temperature, largest) can Abort.Panic
            # Keep a possible mistake distinguishable from certain success.
            nextafter(0.0, 1.0) if possible and probability == 0.0 else probability

        def largest_of(logits: view[f64]) -> f64 can[Abort.Panic]:
            for value in logits |largest: f64 = UNREACHABLE| -> largest:
                largest <- value if value > largest else largest

        # Whether rows of WIDTH logits and their readings fill OUTPUT, and every class has a group.
        def formed(logits: usize, reading: usize, groups: view[i64], output: usize, width: i64, entries: i64, temperature: f64) -> bool can[Abort.Panic]:
            return false if width <= 0 or entries <= 0 or logits.i64() % width != 0 or reading != logits or output.i64() != logits.i64() / width
            return false if (groups.len.i64() != width and groups.len != 0) or (groups.len == 0 and entries != width)
            temperature > 0.0 and finite(temperature) and all group in groups where group >= 0 and group < entries

        # The first largest entry of a reading, or -1 where it holds what is no weight.
        def first_largest(reading: view[f64]) -> i64 can[Abort.Panic]:
            for index, weight in reading.enumerate() |top: i64 = 0| -> top:
                return -1 if weight < 0.0 or not finite(weight)
                top <- index.i64() if weight > reading[top] else top

        def first_largest_integer(reading: view[i64], unsigned: bool) -> i64 can[Abort.Panic]:
            for index, weight in reading.enumerate() |top: i64 = 0| -> top:
                return -1 if not unsigned and weight < 0
                top <- index.i64() if exceeds(weight, reading[top], unsigned) else top

        # The risk of the entry TOP of one row, or null where the row holds no logits.
        def row_risk(logits: view[f64], groups: view[i64], top: i64, temperature: f64) -> f64? can[Memory.Allocate, Abort.Panic]:
            return null if top < 0 or any value in logits where value != value or value == -UNREACHABLE
            largest: f64 = largest_of(logits)
            return null if largest == UNREACHABLE
            outside(logits, groups, top if groups.len == 0 else groups[top], temperature, largest)

    public:
        # Calibrated decision risk per row, selected from the caller's reading.
        def rows_into(logits: view[f64], reading: view[f64], groups: view[i64], output: mutable view[f64], width: i64, entries: i64, temperature: f64) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if not formed(logits.len, reading.len, groups, output.len, width, entries, temperature)
            for row in 0..<output.len.i64() |output|:
                output[row] <- get row_risk(logits[row * width:(row + 1) * width], groups, first_largest(reading[row * width:(row + 1) * width]), temperature) else return -1
            0

        # Select each row using exact signed or unsigned integer weights.
        def integer_rows_into(logits: view[f64], reading: view[i64], groups: view[i64], output: mutable view[f64], width: i64, entries: i64, temperature: f64, unsigned: bool) -> i64 can[Memory.Allocate, Abort.Panic]:
            return -1 if not formed(logits.len, reading.len, groups, output.len, width, entries, temperature)
            for row in 0..<output.len.i64() |output|:
                output[row] <- get row_risk(logits[row * width:(row + 1) * width], groups, first_largest_integer(reading[row * width:(row + 1) * width], unsigned), temperature) else return -1
            0

        # Risk for a caller-selected class in a caller-declared partition.
        def of_class(logits: view[f64], groups: view[i64], entries: i64, temperature: f64, top: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            return log(-1.0) if top < 0 or top >= logits.len.i64() or groups.len != logits.len
            outside(logits, groups, groups[top], temperature, largest_of(logits))

        # Choose from the caller's actual reading and charge its selected group.
        def of_reading(logits: view[f64], reading: view[f64], groups: view[i64], entries: i64, temperature: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            return log(-1.0) if logits.len == 0 or reading.len != logits.len
            of_class(logits, groups, entries, temperature, first_largest(reading))

        # The risk of the first largest individual logit.
        def of_largest(logits: view[f64], groups: view[i64], entries: i64, temperature: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            top: i64 =
                for index, value in logits.enumerate() |top: i64 = 0| -> top:
                    top <- index.i64() if value > logits[top] else top
            of_class(logits, groups, entries, temperature, top)
