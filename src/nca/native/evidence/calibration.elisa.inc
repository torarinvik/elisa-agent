"""
Calibrated decisions (THEORY §20, §37). An expert's log weights are read
through a temperature fitted to observations whose right class is known, one
for each decision the expert serves and, if wanted, for each group of inputs.

A decision ranges over some columns of the observations and puts each in a
group: `columns` and `groups` run side by side. Both empty means every column
by itself.
"""
include "estimation/temperature.elisa"
extern nextafter(x: f64, y: f64) -> f64
extern pow(x: f64, y: f64) -> f64
extern log10(x: f64) -> f64

error CalibrationError:
    # The arrays do not belong together.
    Shape
    # A temperature is not positive and finite, or a label or a group is out of range.
    Setting
    # The observations hold what is no log weight, or no temperature explains their labels.
    Unfitted

struct ServedDecision:
    columns: view[i64]
    groups: view[i64]
    entries: usize

struct FittedTemperature:
    # Observations whose right class the decision ranges over. The temperature is one if there are none.
    matched: usize
    temperature: f64

module Calibration:
    private:
        const Coldest: f64 = 0.1
        const Hottest: f64 = 8.0
        const Steps: usize = 120

        # The temperatures tried, evenly apart in their logarithms.
        def tried() -> f64[Steps]:
            step = (log10(Hottest) - log10(Coldest)) / (Steps - 1).f64()
            [Coldest if index == 0 else Hottest if index == Steps - 1 else pow(10.0, index.f64() * step + log10(Coldest)) for index in 0..<Steps]

        def positive(temperature: f64) -> bool:
            temperature > 0.0 and temperature - temperature == 0.0

        def undivided(decision: ServedDecision) -> bool:
            decision.columns.len == 0 and decision.groups.len == 0

        # The first of the temperatures with the smallest loss, if any loss is finite.
        def best(losses: view[f64], temperatures: view[f64]) -> f64 error[CalibrationError] can[Abort.Panic]:
            raise CalibrationError.Unfitted if any loss in losses where loss != loss or loss == log(0.0)
            place = (index if losses[index] < losses[best] else best for index in 0..<losses.len with best: usize = 0)
            raise CalibrationError.Unfitted if losses[place] == -log(0.0)
            temperatures[place]

        def fitted(logits: view[f64], targets: view[i64], groups: view[i64], entries: usize) -> f64 error[CalibrationError] can[Abort.Panic, Memory.Allocate]:
            temperatures = tried()
            catch Temperature::losses(logits, targets, groups, entries.i64(), temperatures[:], true):
                losses: try best(losses[:], temperatures[:])
                error _: raise CalibrationError.Unfitted

        def places(count: usize) -> darray[i64] can[Memory.Allocate]:
            [index.i64() for index in 0..<count]

        # Fit to the rows PICKED, whose right groups are TARGETS.
        def fitted_rows(logits: view[f64], width: usize, picked: view[i64], targets: view[i64], decision: ServedDecision) -> FittedTemperature error[CalibrationError] can[Abort.Panic, Memory.Allocate]:
            return FittedTemperature{matched: 0, temperature: 1.0} if picked.len == 0
            chosen: darray[f64] = [logits[picked[place / decision.columns.len].usize() * width + decision.columns[place % decision.columns.len].usize()] for place in 0..<picked.len * decision.columns.len]
            FittedTemperature{matched: picked.len, temperature: try fitted(chosen[:], targets, decision.groups, decision.entries)}

        # The place of LABEL among the columns, or -1.
        def place_of(columns: view[i64], label: i64) -> i64 can[Abort.Panic]:
            for index, column in columns.enumerate():
                return index.i64() if column == label
            -1

        def distinct(columns: view[i64], width: usize) -> bool can[Abort.Panic, Memory.Allocate]:
            for column in columns |met: mutable darray[bool] = [false for _ in 0..<width]| -> true:
                return false if column < 0 or column >= width.i64() or met[column]
                met[column] <- true

        def grouped_within(groups: view[i64], entries: usize) -> bool can[Abort.Panic]:
            not (any group in groups where group < 0 or group >= entries.i64())

        # The highest log weight and the group of the first largest weight.
        def decided(logits: view[f64], weights: view[f64], groups: view[i64]) -> (largest: f64, group: i64) error[CalibrationError] can[Abort.Panic]:
            requires logits.len == weights.len
            largest, top =
                for index in 0..<logits.len |largest: mutable f64 = log(0.0), top: mutable usize = 0| -> (largest, top):
                    raise CalibrationError.Unfitted if logits[index] != logits[index] or logits[index] == -log(0.0) or not (weights[index] >= 0.0 and weights[index] - weights[index] == 0.0)
                    largest <- logits[index] if logits[index] > largest else largest
                    top <- index if weights[index] > weights[top] else top
            raise CalibrationError.Unfitted if largest == log(0.0)
            (largest, top.i64() if groups.len == 0 else groups[top])

        def whole_rows(length: usize, width: usize, rows: usize) -> bool:
            width > 0 and length % width == 0 and length / width == rows

    public:
        # The log weights of an expert's output. Weights are finite and not negative, one at least is positive, and
        # nought counts as the least positive number.
        def logs(weights: view[f64], output: mutable view[f64]) -> void error[CalibrationError] can[Abort.Panic]:
            raise CalibrationError.Shape if weights.len != output.len
            raise CalibrationError.Unfitted if:
                any weight in weights where not (weight >= 0.0 and weight - weight == 0.0)
                not (any weight in weights where weight > 0.0)
            for index, weight in weights.enumerate() |output|:
                output[index] <- log(weight if weight > 0.0 else nextafter(0.0, 1.0))

        # The temperature under which the observations best foretell their labels' groups. LOGITS holds one row of
        # WIDTH log weights for each label. Rows whose label the decision does not range over are left out.
        def temperature(logits: view[f64], width: usize, labels: view[i64], decision: ServedDecision) -> FittedTemperature error[CalibrationError] can[Abort.Panic, Memory.Allocate]:
            raise CalibrationError.Shape if not whole_rows(logits.len, width, labels.len) or decision.columns.len != decision.groups.len
            if undivided(decision):
                raise CalibrationError.Setting if any label in labels where label < 0 or label >= width.i64()
                return FittedTemperature{matched: 0, temperature: 1.0} if labels.len == 0
                every: darray[i64] = places(width)
                return FittedTemperature{matched: labels.len, temperature: try fitted(logits, labels, every[:], width)}
            raise CalibrationError.Setting if not distinct(decision.columns, width) or not grouped_within(decision.groups, decision.entries)
            picked: darray[i64] = [row.i64() for row in 0..<labels.len if place_of(decision.columns, labels[row]) >= 0]
            targets: darray[i64] = [decision.groups[place_of(decision.columns, labels[row])] for row in picked]
            try fitted_rows(logits, width, picked[:], targets[:], decision)

        # One temperature for each group of inputs, fitted to that group's own observations. MEMBERS names each
        # row's group. A group without observations is given 0, since nothing was learned of it.
        def grouped(logits: view[f64], width: usize, labels: view[i64], members: view[i64], temperatures: mutable view[f64]) -> void error[CalibrationError] can[Abort.Panic, Memory.Allocate]:
            raise CalibrationError.Shape if not whole_rows(logits.len, width, labels.len) or members.len != labels.len
            raise CalibrationError.Setting if:
                any label in labels where label < 0 or label >= width.i64()
                any member in members where member < 0 or member >= temperatures.len.i64()
            every: darray[i64] = places(width)
            decision = ServedDecision{columns: every[:], groups: every[:], entries: width}
            for group in 0..<temperatures.len |temperatures|:
                fit =
                    picked: darray[i64] = [row.i64() for row in 0..<members.len if members[row] == group.i64()]
                    targets: darray[i64] = [labels[row] for row in picked]
                    try fitted_rows(logits, width, picked[:], targets[:], decision)
                temperatures[group] <- fit.temperature if fit.matched > 0 else 0.0

        # The chance that each row's decision is wrong. The decision picks the group of its first largest weight.
        # LOGITS and WEIGHTS hold one row after another of the columns the decision ranges over.
        def risks(logits: view[f64], weights: view[f64], groups: view[i64], entries: usize, temperature: f64, output: mutable view[f64]) -> void error[CalibrationError] can[Abort.Panic, Memory.Allocate]:
            width = groups.len if groups.len > 0 else entries
            raise CalibrationError.Shape if not whole_rows(logits.len, width, output.len) or weights.len != logits.len
            raise CalibrationError.Setting if not positive(temperature) or not grouped_within(groups, entries)
            for row in 0..<output.len |output|:
                output[row] <-
                    wrong =
                        values = logits[row * width:(row + 1) * width]
                        choice = try decided(values, weights[row * width:(row + 1) * width], groups)
                        Temperature::outside_group(values, groups, choice.group, temperature, choice.largest)
                    # A possible mistake stays distinct from certain success.
                    nextafter(0.0, 1.0) if wrong.possible and wrong.probability == 0.0 else wrong.probability

        # Each row's chances of the decision's groups, or their logarithms.
        def shares(logits: view[f64], groups: view[i64], entries: usize, temperature: f64, logarithmic: bool, output: mutable view[f64]) -> void error[CalibrationError] can[Abort.Panic, Memory.Allocate]:
            raise CalibrationError.Shape if entries == 0 or groups.len == 0 or logits.len % groups.len != 0 or output.len != logits.len / groups.len * entries
            raise CalibrationError.Setting if not positive(temperature) or not grouped_within(groups, entries)
            catch Temperature::grouped_into(logits, groups, output, entries.i64(), temperature, logarithmic):
                _: return
                error _: raise CalibrationError.Unfitted
