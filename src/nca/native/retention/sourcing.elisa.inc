# Cases made by a native source (§20.22), so a decision's data never passes through Python. A
# source exports
#
#     export fn nca_cases_v1(settings: view[u8], first: i64, count: i64, inputs: mutable view[u8], input_ends: mutable view[i64], labels: mutable view[u8], label_ends: mutable view[i64]) -> i64
#
# which writes cases `first ..< first + count` of the stream its settings name, packed as
# recorded cases are (input i ending at `input_ends[i]`, label i at `label_ends[i]`). Case i
# depends only on the settings and i, so a stream is reproducible and holds no state between
# calls. It returns 0, -1 where it cannot make the cases, or more than the smaller of the two
# byte buffers where it needs buffers of that many bytes; it is then called once more with them,
# and a second request for more room makes the source unavailable (Lean `Sourcing`).

# Cases a source made, packed and owned.
struct SourcedCases:
    inputs: mutable darray[u8]
    input_ends: mutable darray[i64]
    labels: mutable darray[u8]
    label_ends: mutable darray[i64]

extend Native:
    private:
        effect CaseSupply:
            def supply(settings: view[u8], first: i64, count: i64, made: mutable SourcedCases&) -> i64

        handler static LibrarySource(entry: void&) for CaseSupply:
            def supply(settings: view[u8], first: i64, count: i64, made: mutable SourcedCases&) -> i64:
                # An empty span points at the inputs; its length says it is empty.
                status: i64 = entry.call_as[fn(u8&, usize, i64, i64, u8&, usize, i64&, usize, u8&, usize, i64&, usize) -> i64](&settings[0] if settings.len > 0 else &made.inputs[0], settings.len, first, count, &made.inputs[0], made.inputs.count, &made.input_ends[0], made.input_ends.count, &made.labels[0], made.labels.count, &made.label_ends[0], made.label_ends.count) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                status if status >= -1 else -1

        # Bytes per case a source is first offered for each buffer.
        const FirstRoomPerCase: i64 = 256

        def sourced(path: view[u8], settings: view[u8], first: i64, count: i64) -> SourcedCases error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if first < 0 or count < 1 or first > 9223372036854775807 - count
            made: SourcedCases? =
                if (load(try library_path(path), "nca_cases_v1") can Global{Read,Write}) is source:
                    library_cases(source, settings, first, count)
                else:
                    null
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            get made else raise EpisodeError.Unavailable

        def library_cases(source: Loaded, settings: view[u8], first: i64, count: i64) -> SourcedCases? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can CaseSupply with LibrarySource(source.step):
                return filled(settings, first, count, Native::FirstRoomPerCase * count)

        # The source's cases in buffers of `room` bytes each, grown while it needs more; none where
        # it cannot make them.
        def filled(settings: view[u8], first: i64, count: i64, room: i64) -> SourcedCases? can[Memory.Allocate, Abort.Panic, CaseSupply]:
            # A source sizes its cases from its settings and their indices alone, so after it names
            # the room it needs, a second call with that room makes them; a source that asks again
            # breaks the contract and is unavailable rather than called without end.
            for _ in 0..<2 |room: mutable i64 = room, made: mutable SourcedCases = SourcedCases{inputs: [], input_ends: [], labels: [], label_ends: []}, status: mutable i64 = -1| -> (made if status == 0 else null):
                made <- SourcedCases{inputs: [0.u8() for _ in 0..<room], input_ends: [0 for _ in 0..<count], labels: [0.u8() for _ in 0..<room], label_ends: [0 for _ in 0..<count]}
                status <- CaseSupply.supply(settings, first, count, made)
                break if status <= 0 or status <= room
                room <- status

        # The bytes a packing's last piece ends at, within the buffer; the packing check refuses
        # ends past it.
        def filled_length(ends: view[i64], room: usize) -> usize can[Abort.Panic]:
            last: i64 = ends[ends.len - 1]
            last.usize() if last >= 0 and last.usize() <= room else room

        def acquire_source_with_rule(examining: Examining, rule: AcquisitionRule, drawing: Drawing, source: view[u8], settings: view[u8], parameters: mutable view[u8], counters: mutable view[i64], level: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if drawing.train < 1 or rule.cases < 1 or rule.cases > LargestExactCount - drawing.train
            made: SourcedCases = try sourced(source, settings, drawing.first, drawing.train + rule.cases) can Global{Read,Write}
            try acquire_planned(examining, rule, Drawing{train: drawing.train, batch_limit: drawing.batch_limit, first: 0}, LabelledCases{inputs: made.inputs[0:filled_length(made.input_ends[0:made.input_ends.count], made.inputs.count)], input_ends: made.input_ends[0:made.input_ends.count], labels: made.labels[0:filled_length(made.label_ends[0:made.label_ends.count], made.labels.count)], label_ends: made.label_ends[0:made.label_ends.count]}, parameters, counters, level) can Global{Read,Write}

        effect StreamSettings:
            def at(index: usize) -> view[u8]

        handler static BorrowedSettings(rows: view[view[u8]]) for StreamSettings:
            def at(index: usize) -> view[u8]:
                rows[index]

        handler static PackedSettings(data: view[u8], ends: view[i64]) for StreamSettings:
            def at(index: usize) -> view[u8]:
                packed_piece(data, ends, index)

        def first_decisions(examining: Examining, plan: DecisionPlan, drawing: Drawing, source: view[u8], streams: usize, room: i64, parameters: mutable view[u8], counters: mutable view[i64], levels: mutable view[f64]) -> void error[EpisodeError] can[StreamSettings, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if room < 0 or levels.len != streams or counters.len != Acquisition::Counters * streams
            raise EpisodeError.InvalidContract if streams > 0 and room.usize() > parameters.len / streams
            raise EpisodeError.InvalidContract if parameters.len != room.usize() * streams
            return if streams == 0
            rule: AcquisitionRule = try acquisition_rule(plan, drawing)
            for stream in 0..<streams |parameters, counters, levels|:
                try acquire_source_with_rule(examining, rule, drawing, source, StreamSettings.at(stream), parameters[room.usize() * stream:room.usize() * (stream + 1)], counters[Acquisition::Counters * stream:Acquisition::Counters * (stream + 1)], levels[stream:stream + 1]) can Global{Read,Write}

    public:
        # One acquisition decision (acquire_fitted) on the cases the source at `source` makes from
        # `drawing.first` on: the training cases and every case the plan's test may draw.
        def acquire_sourced(examining: Examining, plan: DecisionPlan, drawing: Drawing, source: view[u8], settings: view[u8], parameters: mutable view[u8], counters: mutable view[i64], level: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            rule: AcquisitionRule = try acquisition_rule(plan, drawing)
            try acquire_source_with_rule(examining, rule, drawing, source, settings, parameters, counters, level) can Global{Read,Write}

        # A decision on each of many streams of one source, all with one learner and plan:
        # stream k's settings end at `settings_ends[k]`, its parameters are written to its `room`
        # bytes of `parameters` and its outcome to its seven counters and its level. A stream whose
        # learner needs more room says so in its counters (Acquisition::NeedsRoom), as one alone does.
        def acquire_sourced_many(examining: Examining, plan: DecisionPlan, drawing: Drawing, source: view[u8], settings: view[u8], settings_ends: view[i64], room: i64, parameters: mutable view[u8], counters: mutable view[i64], levels: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            # Empty settings are valid. Check all spans before invoking any provider.
            for stop in settings_ends |start: mutable i64 = 0|:
                raise EpisodeError.InvalidContract if stop < start or stop.usize() > settings.len
                start <- stop
            can StreamSettings with PackedSettings(settings, settings_ends):
                try first_decisions(examining, plan, drawing, source, settings_ends.len, room, parameters, counters, levels) can Global{Read,Write}

        def acquire_source_rows(examining: Examining, plan: DecisionPlan, drawing: Drawing, source: view[u8], settings: view[view[u8]], room: i64, parameters: mutable view[u8], counters: mutable view[i64], levels: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can StreamSettings with BorrowedSettings(settings):
                try first_decisions(examining, plan, drawing, source, settings.len, room, parameters, counters, levels) can Global{Read,Write}
