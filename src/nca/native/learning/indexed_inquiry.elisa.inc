"""
An inquiring learner given whole batches: judgements to learn from, then situations to vote on, each a
row of codes for all probes (THEORY §54).
"""
include "./inquiry_learner.elisa.inc"

module IndexedInquiries:
    public:
        # Judgements, then situations to vote on.
        struct InquiryBatch:
            codes: view[i64]
            actions: view[i64]
            good: view[u8]
            queries: view[i64]
            asked: view[i64]

        # Several batches, each up to a place among the judgements and one among the situations.
        struct InquirySchedule:
            batch: InquiryBatch
            ends: view[i64]
            query_ends: view[i64]

        struct ScheduleVotes:
            # The probes looked at, and how many of them were looked at after each batch, -1 where it was not reached.
            probes: mutable view[i64]
            lengths: mutable view[i64]
            tallies: mutable view[f64]

        struct IndexedInquiryBuffers:
            codes: mutable view[i64]
            actions: mutable view[i64]
            verdicts: mutable view[u8]
            queries: mutable view[i64]
            asked: mutable view[i64]

        struct IndexedInquiryBatchSize:
            judgments: usize
            queries: usize

        effect IndexedInquiryStream:
            # Fill the prefixes described by the returned sizes. Null ends the stream.
            def next(codes: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], queries: mutable view[i64], asked: mutable view[i64]) -> IndexedInquiries::IndexedInquiryBatchSize? error[EpisodeError]
            def observe(probes: view[i64], tallies: view[f64]) -> void

        # Learn from the judgements and vote on the situations. A batch that is not whole teaches nothing.
        def step(state: mutable InquiryState&, batch: InquiryBatch&, tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if not whole(state, batch, tallies)
            try admitted(state, batch, tallies)

        # The batches of a schedule in order, and how many probes are looked at in the end. A schedule that is not
        # whole teaches nothing. Where a batch fails, those before it stay learned, with their lengths and votes.
        def replay(state: mutable InquiryState&, schedule: InquirySchedule&, output: mutable ScheduleVotes&) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            for index in 0..<output.lengths.len |output|:
                output.lengths[index] <- -1
            raise EpisodeError.InvalidContract if:
                not whole(state, schedule.batch, output.tallies) or not room_for(state, output.probes.len)
                output.lengths.len != schedule.ends.len or schedule.ends.len != schedule.query_ends.len
                not rising(schedule.ends, schedule.batch.actions.len) or not rising(schedule.query_ends, schedule.batch.asked.len)
            for index in 0..<schedule.ends.len |state, output|:
                _ = |state, output|
                    first: usize = 0 if index == 0 else schedule.query_ends[index - 1].usize()
                    last: usize = schedule.query_ends[index].usize()
                    try admitted(state, part(state, schedule, index), output.tallies[2 * first:2 * last])
                output.lengths[index] <- looked_at(state, output.probes).i64()
            looked_at(state, output.probes)

        # Write the probes looked at, and give how many there are.
        def looked_at(state: InquiryState&, probes: mutable view[i64]) -> usize can[Abort.Panic]:
            for place, probe in state.view.enumerate() |probes| -> state.view.count:
                probes[place] <- probe

        # Whether there is room for as many probes as may be looked at.
        def room_for(state: InquiryState&, room: usize) -> bool:
            probes: usize = state.settings.probes
            limit: i64 = state.settings.limit
            room <= probes and (room == probes or (limit >= 0 and limit.usize() <= room))

        # Step through at most `limit` batches of the stream in the same buffers, showing it what each came to before
        # it fills the next. How many there were.
        def run(state: mutable InquiryState&, input: mutable IndexedInquiryBuffers&, tallies: mutable view[f64], limit: usize) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic, IndexedInquiryStream]:
            raise EpisodeError.InvalidContract if:
                input.actions.len != input.verdicts.len or tallies.len != 2 * input.asked.len
                not shaped(input.codes.len, state.settings.probes, input.actions.len) or not shaped(input.queries.len, state.settings.probes, input.asked.len)
            for _ in 0..<limit |state, input, tallies, received: usize = 0| -> received:
                size: IndexedInquiryBatchSize = get (try IndexedInquiryStream.next(input.codes, input.actions, input.verdicts, input.queries, input.asked)) else break
                received <- received + 1
                try taken(state, input, size, tallies)

    private:
        # Learn and vote as the stream's buffers ask, and show it what came of it.
        def taken(state: mutable InquiryState&, input: IndexedInquiryBuffers&, size: IndexedInquiryBatchSize, tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, IndexedInquiryStream]:
            raise EpisodeError.InvalidContract if size.judgments > input.actions.len or size.queries > input.asked.len
            try step(state, filled(input, size, state.settings.probes), tallies[:2 * size.queries])
            IndexedInquiryStream.observe(state.view[:], tallies[:2 * size.queries])

        # What the stream filled of its buffers.
        def filled(input: IndexedInquiryBuffers&, size: IndexedInquiryBatchSize, width: usize) -> InquiryBatch can[Abort.Panic]:
            InquiryBatch{codes: input.codes[:size.judgments * width], actions: input.actions[:size.judgments], good: input.verdicts[:size.judgments], queries: input.queries[:size.queries * width], asked: input.asked[:size.queries]}

        def shaped(entries: usize, width: usize, rows: usize) -> bool can[Abort.Panic]:
            return entries == 0 if width == 0
            entries % width == 0 and entries / width == rows

        def rising(ends: view[i64], count: usize) -> bool can[Abort.Panic]:
            last: usize =
                for end in ends |previous: usize = 0| -> previous:
                    return false if end < 0 or end.usize() < previous or end.usize() > count
                    previous <- end.usize()
            last == count

        def whole(state: InquiryState&, batch: InquiryBatch&, tallies: view[f64]) -> bool can[Abort.Panic]:
            Inquiries::valid(state, batch.codes, batch.actions, batch.good) and Inquiries::rows_valid(state, batch.queries, batch.asked) and tallies.len == 2 * batch.asked.len

        def part(state: InquiryState&, schedule: InquirySchedule&, index: usize) -> InquiryBatch can[Abort.Panic]:
            width: usize = state.settings.probes
            start: usize = 0 if index == 0 else schedule.ends[index - 1].usize()
            stop: usize = schedule.ends[index].usize()
            first: usize = 0 if index == 0 else schedule.query_ends[index - 1].usize()
            last: usize = schedule.query_ends[index].usize()
            InquiryBatch{codes: schedule.batch.codes[start * width:stop * width], actions: schedule.batch.actions[start:stop], good: schedule.batch.good[start:stop], queries: schedule.batch.queries[first * width:last * width], asked: schedule.batch.asked[first:last]}

        def admitted(state: mutable InquiryState&, batch: InquiryBatch&, tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            _ = try Inquiries::judge(state, batch.codes, batch.actions, batch.good)
            try Inquiries::votes(state, batch.queries, batch.asked, tallies)
