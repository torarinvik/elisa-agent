# Exact replay of two prepared compositions. Every case starts with an
# empty prior answer and has its own copy of each graph's budget.

struct ReplayGraph:
    program: view[i64]
    paths: view[u8]
    columns: view[i64]
    confidence: f64

struct GraphReplayWorkspace:
    scratch: mutable view[u8]
    answers: mutable view[u8]
    lengths: mutable view[i64]
    choices: mutable view[i64]
    staged: mutable view[u8]

struct GraphReplayVerdict:
    accepted: bool
    retained_losses: i64
    retained_wins: i64
    current_losses: i64
    current_wins: i64

extend Native:
    private:
        struct CheckedReplayGraph:
            codes: view[i64]
            calls: darray[GraphCall]
            episode: GraphEpisode
            givens: i64
            cost: i64
            applications: i64
            ports: i64

        def checked_replay_graph(graph: ReplayGraph, cases: RetainedCases&, work: GraphReplayWorkspace&) -> CheckedReplayGraph error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            program = graph.program
            raise EpisodeError.InvalidContract if program.len < 4 or program[0] < 0 or program[1] < 0
            givens: i64 = program[0]
            episode = GraphEpisode{target: 0, budget: program[1], capacity: program[2],
                                   intermediate_capacity: program[3], confidence: graph.confidence, tape_cells: 0}
            try check_observations(episode, givens, cases.inputs, cases.input_ends, work.answers.len, work.lengths.len, work.choices.len)
            codes = program[4:]
            calls = try packed_calls(graph.paths, graph.columns)
            cost, applications, ports = try tape_statistics(codes, calls[0:calls.count], givens, episode.budget)
            rows: i64 = work.lengths.len.i64()
            raise EpisodeError.ResourceLimit if cost < 0 or (rows > 0 and cost > 9223372036854775807 / rows)
            if rows > 0 and applications > 0:
                largest = largest_row(cases.input_ends, givens)
                raise EpisodeError.ResourceLimit if:
                    largest > work.scratch.len.i64()
                    applications - 1 > (work.scratch.len.i64() - largest) / episode.intermediate_capacity
            # No row can spend more than cost. Reserving that amount for each
            # row makes this equivalent to a per-case budget even on abstention.
            CheckedReplayGraph{codes: codes, calls: calls, episode: GraphEpisode{..episode, budget: cost * rows},
                               givens: givens, cost: cost, applications: applications, ports: ports}

        def replay_graph_answers(graph: CheckedReplayGraph&, cases: RetainedCases&, work: mutable GraphReplayWorkspace&, first: usize) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            _ = try execute_graph(graph.calls[0:graph.calls.count], graph.codes, graph.cost, graph.applications,
                                  graph.ports, graph.givens, false, graph.episode, cases.inputs, cases.input_ends,
                                  work.scratch, work.answers, work.lengths, work.choices) can Global{Read,Write}
            for row, stop in cases.label_ends.enumerate() |work, start: i64 = 0|:
                work.staged[first + row] <-
                    correct: bool =
                        length: i64 = work.lengths[row]
                        offset: i64 = row.i64() * graph.episode.capacity
                        length > 0 and same_bytes(work.answers[offset:offset + length], cases.labels[start:stop])
                    1 if correct else 0
                start <- stop

    public:
        def replay_graphs(current: ReplayGraph, candidate: ReplayGraph, cases: RetainedCases, work: mutable GraphReplayWorkspace, max_losses: i64, outcomes: mutable view[u8]) -> GraphReplayVerdict error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            tallies: i64[4] = |work|
                count: usize = cases.label_ends.len
                raise EpisodeError.InvalidContract if:
                    max_losses < 0 or work.lengths.len != count
                    work.staged.len / 2 != count or work.staged.len % 2 != 0 or outcomes.len != work.staged.len
                raise EpisodeError.InvalidObservation if cases.baseline.len != count or (any bit in cases.baseline where bit > 1)
                try check_packed(cases.labels, cases.label_ends)
                _ = |work|
                    current_graph = try checked_replay_graph(current, &cases, &work)
                    candidate_graph = try checked_replay_graph(candidate, &cases, &work)
                    raise EpisodeError.InvalidContract if current_graph.givens != candidate_graph.givens
                    try replay_graph_answers(&current_graph, &cases, &work, 0) can Global{Read,Write}
                    try replay_graph_answers(&candidate_graph, &cases, &work, count) can Global{Read,Write}
                for row, baseline in cases.baseline.enumerate() |counts: mutable i64[4] = []| -> counts:
                    tallied(counts[:], 0, baseline == 1, work.staged[row] == 1, work.staged[count + row] == 1)
            for index, bit in work.staged.enumerate() |outcomes|:
                outcomes[index] <- bit
            GraphReplayVerdict{accepted: tallies[0] <= max_losses and tallies[2] <= max_losses,
                               retained_losses: tallies[0], retained_wins: tallies[1],
                               current_losses: tallies[2], current_wins: tallies[3]}
