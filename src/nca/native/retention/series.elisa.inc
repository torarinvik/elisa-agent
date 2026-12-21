# Consecutive decisions share one decreasing confidence schedule. Advance
# from actual draws, including short or rejected tests, never the planned size.
struct AcquisitionSeries:
    confidence: f64
    tolerance: f64
    cases: i64
    index: i64
    room: usize

extend Native:
    private:
        effect AcquisitionInput:
            def decide(examining: Examining, rule: AcquisitionRule, drawing: Drawing, parameters: mutable view[u8], counters: mutable view[i64], level: mutable view[f64]) -> void error[EpisodeError]

        handler static PackedInput(cases: LabelledCases) for AcquisitionInput:
            def decide(examining: Examining, rule: AcquisitionRule, drawing: Drawing, parameters: mutable view[u8], counters: mutable view[i64], level: mutable view[f64]) -> void error[EpisodeError]:
                try acquire_checked(examining, rule, drawing, cases, parameters, counters, level) can Global{Read,Write}

        handler static GeneratedInput(source: view[u8], settings: view[u8]) for AcquisitionInput:
            def decide(examining: Examining, rule: AcquisitionRule, drawing: Drawing, parameters: mutable view[u8], counters: mutable view[i64], level: mutable view[f64]) -> void error[EpisodeError]:
                try acquire_source_with_rule(examining, rule, drawing, source, settings, parameters, counters, level) can Global{Read,Write}

        def consecutive(examining: Examining, series: AcquisitionSeries, drawing: Drawing, parameters: mutable view[u8], counters: mutable view[i64], levels: mutable view[f64], progress: mutable view[i64]) -> void error[EpisodeError] can[AcquisitionInput, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if:
                progress.len != 2 or drawing.train < 1 or drawing.batch_limit < 0 or drawing.first < 0
                series.index < 0 or series.index > 67108864 or levels.len > 67108864 - series.index.usize()
                series.cases < 1 or series.cases > LargestExactCount - drawing.train
                not (series.confidence >= 1.0e-280 and series.confidence < 1.0 and series.tolerance > 0.0 and series.tolerance < 1.0)
                counters.len != Acquisition::Counters * levels.len
                levels.len > 0 and series.room > parameters.len / levels.len
                parameters.len != series.room * levels.len
            progress[0] <- 0
            progress[1] <- 0
            cutoffs: darray[i64] = |levels|
                limits: mutable darray[i64] = [0 for _ in 0..<levels.len]
                _ = |levels, limits|
                    output: mutable view[i64] = limits[:]
                    assert(levels.len == output.len and series.cases >= 1 and series.index >= 0 and series.index + output.len.i64() <= 67108864)
                    assert(series.confidence >= 1.0e-280 and series.confidence < 1.0 and series.tolerance > 0.0 and series.tolerance < 1.0)
                    decision_cutoffs(series.confidence, series.index, 1, series.cases, series.tolerance, levels, output)
                limits
            raise EpisodeError.ResourceLimit if any cutoff in cutoffs where cutoff == -2 or cutoff >= series.cases
            for index, cutoff in cutoffs.enumerate() |parameters, counters, levels, progress|:
                row: usize = Acquisition::Counters * index
                _ = |parameters, counters, levels|
                    next_draw: Drawing =
                        first: i64 = drawing.first + progress[1]
                        raise EpisodeError.ResourceLimit if first > 9223372036854775807 - drawing.train - series.cases
                        Drawing{..drawing, first: first}
                    rule = AcquisitionRule{cases: series.cases, cutoff: cutoff, level: levels[index]}
                    try AcquisitionInput.decide(examining, rule, next_draw, parameters[series.room * index:series.room * (index + 1)], counters[row:row + Acquisition::Counters], levels[index:index + 1]) can Global{Read,Write}
                break if counters[row] == Acquisition::NeedsRoom
                progress[0] += 1
                progress[1] += counters[row + 1]

    public:
        # A later fit can need wider rows. Copy only committed decisions
        # into fresh storage, leaving padding and the retry suffix untouched.
        def widen_parameters(previous: view[u8], expanded: mutable view[u8], count: usize, completed: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                count == 0 or completed > count or expanded.len <= previous.len
                previous.len % count != 0 or expanded.len % count != 0
            return if previous.len == 0
            width = previous.len / count
            stride = expanded.len / count
            for row in 0..<completed |expanded|:
                start = row * width
                for column, value in previous[start:start + width].enumerate() |expanded|:
                    expanded[row * stride + column] <- value

        def acquire_packed_series(examining: Examining, series: AcquisitionSeries, drawing: Drawing, cases: LabelledCases, parameters: mutable view[u8], counters: mutable view[i64], levels: mutable view[f64], progress: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try check_examining(examining, cases)
            raise EpisodeError.InvalidContract if drawing.first.usize() > cases.input_ends.len
            can AcquisitionInput with PackedInput(cases):
                try consecutive(examining, series, drawing, parameters, counters, levels, progress) can Global{Read,Write}

        def acquire_source_series(examining: Examining, series: AcquisitionSeries, drawing: Drawing, source: view[u8], settings: view[u8], parameters: mutable view[u8], counters: mutable view[i64], levels: mutable view[f64], progress: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can AcquisitionInput with GeneratedInput(source, settings):
                try consecutive(examining, series, drawing, parameters, counters, levels, progress) can Global{Read,Write}
