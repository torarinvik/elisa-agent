# An indexed learner owns its admitted rows and relevance state between calls.
extend InquiryLoop:
    public:
        struct IndexedInquiryConfig:
            probes: usize
            actions: usize
            largest: usize
            keep: f64
            odds: bool
            price: f64
            limit: i64

        struct IndexedInquiry:
            private:
                settings: IndexedInquiryConfig
                codes: mutable darray[i64]
                actions: mutable darray[i64]
                good: mutable darray[u8]
                probes: mutable darray[i64]
                offers: mutable darray[f64]
                progress: mutable IndexedProgress
                counted: mutable RelevanceCounts

        def indexed_inquiry(settings: IndexedInquiryConfig) -> IndexedInquiry error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                not (settings.keep >= 0.0 and settings.keep < 1.0) or not (settings.price >= 0.0)
                settings.limit < -1 or settings.largest > 0x7FFFFFFFFFFFFFFF.usize()
            empty: darray[i64] = []
            rules: RelevanceState::Settings = indexed_rules(0, settings.largest, settings.keep, settings.odds)
            IndexedInquiry{settings: settings, codes: [], actions: [], good: [], probes: [0 for _ in 0..<settings.probes], offers: [0.0 for _ in 0..<settings.probes], progress: IndexedProgress{held: 0, values: 1, kinds: 1}, counted: try empty_counts(rules, 0, empty[:])}

        def indexed_view[@owner](state: IndexedInquiry& @owner) -> view[i64] @owner:
            state.probes[:state.progress.held]

        def indexed_judgements(state: IndexedInquiry&) -> usize:
            state.actions.count

        def judge_indexed(state: mutable IndexedInquiry&, codes: view[i64], actions: view[i64], good: view[u8]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                good.len != actions.len or not valid_replay_readings(codes, state.settings.probes, actions.len)
                any verdict in good where verdict > 1
                any action in actions where action < 0 or action.usize() >= state.settings.actions
            return if actions.len == 0
            start: usize = state.actions.count
            state.codes.extend(codes)
            state.actions.extend(actions)
            state.good.extend(good)
            catch admit_indexed_tail(state, start):
                _:
                    return
                error failure:
                    state.codes.resize(start * state.settings.probes)
                    state.actions.resize(start)
                    state.good.resize(start)
                    raise failure

        def indexed_votes(state: mutable IndexedInquiry&, queries: view[i64], asked: view[i64], tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try check_indexed_queries(state, queries, asked, tallies)
            vote_indexed(state, queries, asked, tallies)

        # Validate the following queries before admitting any rows in the batch.
        def step_indexed(state: mutable IndexedInquiry&, codes: view[i64], actions: view[i64], good: view[u8], queries: view[i64], asked: view[i64], tallies: mutable view[f64], probes: mutable view[i64]) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if probes.len != state.settings.probes
            try check_indexed_queries(state, queries, asked, tallies)
            try judge_indexed(state, codes, actions, good)
            vote_indexed(state, queries, asked, tallies)
            for index, probe in indexed_view(state).enumerate() |probes|:
                probes[index] <- probe
            state.progress.held

    private:
        def check_indexed_queries(state: IndexedInquiry&, queries: view[i64], asked: view[i64], tallies: view[f64]) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                tallies.len % 2 != 0 or tallies.len / 2 != asked.len
                not valid_replay_readings(queries, state.settings.probes, asked.len)
                any action in asked where action < 0 or action.usize() >= state.settings.actions

        def vote_indexed(state: mutable IndexedInquiry&, queries: view[i64], asked: view[i64], tallies: mutable view[f64]) -> void can[Memory.Allocate, Abort.Panic]:
            rules: RelevanceState::Settings = indexed_rules(state.progress.held, state.settings.largest, state.settings.keep, state.settings.odds)
            RelevanceState::votes_family(rules, records_of(state.counted), classes_of(state.counted), state.counted.members[:], state.counted.ends[:], queries, asked, tallies, state.settings.probes.i64())

        struct IndexedProgress:
            held: usize
            values: usize
            kinds: usize

        def admit_indexed_tail(state: mutable IndexedInquiry&, start: usize) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            state.progress <- |state|
                values: usize = highest_code(state.codes[start * state.settings.probes:], state.progress.values)
                kinds: usize = highest_code(state.actions[start:], state.progress.kinds)
                held: usize =
                    history: ProbeCosts::Judgements = ProbeCosts::Judgements{codes: state.codes[:], actions: state.actions[:], good: state.good[:], probes: state.settings.probes, values: values, kinds: kinds}
                    try advance_indexed(state.settings, history, &state.counted, start, state.probes[:], state.progress.held, state.offers[:])
                IndexedProgress{held: held, values: values, kinds: kinds}
