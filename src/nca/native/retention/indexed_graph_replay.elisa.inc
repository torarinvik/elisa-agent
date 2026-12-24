include "../storage/directory.elisa.inc"
include "../storage/channel_writes.elisa.inc"
include "../storage/records.elisa.inc"
include "../storage/columns.elisa.inc"
include "../experts.elisa.inc"
include "./replay.elisa.inc"
include "./graph_replay.elisa.inc"

error IndexedGraphReplayError:
    InvalidRequest
    MissingRecord(index: usize)
    EmptyPayload
    Storage(reason: RootError)
    Execution(reason: EpisodeError)
    Preparation(reason: EpisodeError)

struct IndexedGraphCases:
    path: cstr
    channel: view[u8]
    references: view[sview]
    inputs: PayloadWindow
    labels: PayloadWindow
    directory_bytes: usize
    page_bytes: usize
    page_cases: usize

# `outcomes` has 1 or 0 for the current graph on every case and then for the candidate.
struct IndexedGraphReplay:
    verdict: GraphReplayVerdict
    outcomes: darray[u8]

struct IndexedGraphProposal:
    experts: darray[PortExpert]
    contracts: GraphContracts
    target: view[i64]
    givens: darray[PortType]
    episode: GraphEpisode
    witness: view[i64]
    invocations: i64
    paths: view[u8]
    columns: view[i64]

struct IndexedGraphAdmission:
    verdict: GraphReplayVerdict
    outcomes: darray[u8]
    program: darray[i64]

extend IndexedPages:
    private:
        def compile_proposal(proposal: IndexedGraphProposal&) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            if proposal.target.len == 0:
                try Native::prepare_explicit_graph(proposal.experts, proposal.givens, proposal.episode, proposal.witness, proposal.invocations, 0)
            else:
                try Native::prepare_explicit_typed_graph(proposal.contracts, proposal.givens, proposal.episode, proposal.target, proposal.witness, proposal.invocations, 0)

        struct IndexedGraphBuffers:
            input_ends: mutable view[i64]
            label_ends: mutable view[i64]
            bits: mutable view[u8]
            graph: GraphReplayWorkspace

        def score_graph_page(source: IndexedGraphCases&, first: usize, stop: usize, current: ReplayGraph, candidate: ReplayGraph, baseline: view[u8], buffers: mutable IndexedGraphBuffers&, outcomes: mutable view[u8]) -> (verdict: GraphReplayVerdict, count: usize, next_window: usize) error[IndexedGraphReplayError] can[GraphReplayProjection, Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            verdict, count, next_window = |buffers|
                columns: PayloadColumns =
                    catch GraphReplayProjection.read(source, first, stop, buffers.input_ends, buffers.label_ends) can Global{Read,Write}:
                        page: page
                        error failure: raise IndexedGraphReplayError.Storage(failure)
                count: usize = columns.count
                raise IndexedGraphReplayError.EmptyPayload if columns.empty
                raise IndexedGraphReplayError.MissingRecord(first + count) if columns.missing
                raise IndexedGraphReplayError.InvalidRequest if count == 0 or count > stop - first
                verdict: GraphReplayVerdict = |buffers|
                    cases: RetainedCases =
                        labels, ends =
                            if buffers.label_ends.len == 0:
                                (columns.left[:], buffers.input_ends[:count])
                            else:
                                (columns.right[:], buffers.label_ends[:count])
                        RetainedCases{inputs: columns.left[:], input_ends: buffers.input_ends[:count], labels: labels,
                                      label_ends: ends, baseline: baseline[first:first + count]}
                    work = GraphReplayWorkspace{..buffers.graph, lengths: buffers.graph.lengths[:count],
                                                choices: buffers.graph.choices[:count], staged: buffers.graph.staged[:2 * count]}
                    catch Native::replay_graphs(current, candidate, cases, work, count.i64(), buffers.bits[:2 * count]) can Global{Read,Write}:
                        result: result
                        error failure: raise IndexedGraphReplayError.Execution(failure)
                (verdict, count, columns.next_window)
            outcomes[first:first + count] <- buffers.bits[0:count]
            outcomes[source.references.len + first:source.references.len + first + count] <- buffers.bits[count:2 * count]
            (verdict, count, next_window)

    public:
        effect GraphReplayProjection:
            def read(source: IndexedGraphCases&, first: usize, stop: usize, input_ends: mutable view[i64], label_ends: mutable view[i64]) -> PayloadColumns error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]

        handler static FileGraphReplayProjection() for GraphReplayProjection:
            def read(source: IndexedGraphCases&, first: usize, stop: usize, input_ends: mutable view[i64], label_ends: mutable view[i64]) -> PayloadColumns error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
                try lookup_columns(source.path, source.channel, source.references[first:stop], source.inputs, source.labels, input_ends, label_ends, source.directory_bytes, source.page_bytes) can Global{Read,Write}

        # Trusted caller supplies the ordered retained references and attested bits.
        # Publish candidate outcomes and the route-wide counts together.
        def replay_indexed_graphs(current: ReplayGraph, candidate: ReplayGraph, source: IndexedGraphCases, baseline: view[u8], scratch: mutable view[u8], max_losses: i64) -> IndexedGraphReplay error[IndexedGraphReplayError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can GraphReplayProjection with FileGraphReplayProjection():
                return try replay_projected_indexed_graphs(current, candidate, source, baseline, scratch, max_losses) can Global{Read,Write}

        def admit_indexed_graph(current: ReplayGraph, proposal: IndexedGraphProposal, source: IndexedGraphCases, baseline: view[u8], scratch: mutable view[u8], max_losses: i64) -> IndexedGraphAdmission error[IndexedGraphReplayError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can GraphReplayProjection with FileGraphReplayProjection():
                return try admit_projected_graph(current, proposal, source, baseline, scratch, max_losses) can Global{Read,Write}

        # Keep a proposal tape private until both replay comparisons accept.
        def admit_projected_graph(current: ReplayGraph, proposal: IndexedGraphProposal, source: IndexedGraphCases, baseline: view[u8], scratch: mutable view[u8], max_losses: i64) -> IndexedGraphAdmission error[IndexedGraphReplayError] can[GraphReplayProjection, Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            replay, program = |scratch|
                program: darray[i64] =
                    catch compile_proposal(&proposal):
                        words: words
                        error failure: raise IndexedGraphReplayError.Preparation(failure)
                replay: IndexedGraphReplay = |scratch|
                    candidate = ReplayGraph{program: program[:], paths: proposal.paths, columns: proposal.columns, confidence: proposal.episode.confidence}
                    try replay_projected_indexed_graphs(current, candidate, source, baseline, scratch, max_losses) can Global{Read,Write}
                (replay, program if replay.verdict.accepted else [])
            IndexedGraphAdmission{verdict: replay.verdict, outcomes: replay.outcomes, program: program}

        def replay_projected_indexed_graphs(current: ReplayGraph, candidate: ReplayGraph, source: IndexedGraphCases, baseline: view[u8], scratch: mutable view[u8], max_losses: i64) -> IndexedGraphReplay error[IndexedGraphReplayError] can[GraphReplayProjection, Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            totals, outcomes = |scratch|
                count: usize = source.references.len
                raise IndexedGraphReplayError.InvalidRequest if:
                    source.page_cases == 0 or source.inputs.start != 0 or source.labels.start != 0
                    count == 0 or count > 0x7FFFFFFFFFFFFFFF.usize() or count != baseline.len or max_losses < 0
                    current.program.len < 4 or candidate.program.len < 4
                    current.program[0] != 1 or candidate.program[0] != 1
                    current.program[2] <= 0 or candidate.program[2] <= 0
                    any bit in baseline where bit > 1
                page_cases, answer_bytes =
                    page_cases: usize = source.page_cases if source.page_cases < count else count
                    capacity: usize = (current.program[2] if current.program[2] > candidate.program[2] else candidate.program[2]).usize()
                    raise IndexedGraphReplayError.InvalidRequest if page_cases > 0x7FFFFFFFFFFFFFFF.usize() / capacity or page_cases > 0x0FFFFFFFFFFFFFFF.usize()
                    (page_cases, capacity * page_cases)
                input_ends: mutable darray[i64] = [0 for _ in 0..<page_cases]
                label_ends: mutable darray[i64] =
                    if source.inputs.first == source.labels.first and source.inputs.stop == source.labels.stop:
                        []
                    else:
                        [0 for _ in 0..<page_cases]
                answers: mutable darray[u8] = [0 for _ in 0..<answer_bytes]
                lengths: mutable darray[i64] = [0 for _ in 0..<page_cases]
                choices: mutable darray[i64] = [0 for _ in 0..<page_cases]
                staged: mutable darray[u8] = [0 for _ in 0..<(2 * page_cases)]
                bits: mutable darray[u8] = [0 for _ in 0..<(2 * page_cases)]
                buffers: mutable IndexedGraphBuffers =
                    graph = GraphReplayWorkspace{scratch: scratch, answers: answers[:], lengths: lengths[:], choices: choices[:], staged: staged[:]}
                    IndexedGraphBuffers{input_ends: input_ends[:], label_ends: label_ends[:], bits: bits[:], graph: graph}
                while first < count |first: mutable usize = 0, window: mutable usize = page_cases, buffers, totals: mutable i64[4] = [], outcomes: mutable darray[u8] = [0 for _ in 0..<2 * count]| -> (totals, outcomes):
                    verdict, used, next = |buffers, outcomes|
                        stop: usize = first + window if window < count - first else count
                        try score_graph_page(&source, first, stop, current, candidate, baseline, &buffers, outcomes[:]) can Global{Read,Write}
                    totals[0] += verdict.retained_losses
                    totals[1] += verdict.retained_wins
                    totals[2] += verdict.current_losses
                    totals[3] += verdict.current_wins
                    first += used
                    window <- next if next > 0 and next < page_cases else page_cases
            IndexedGraphReplay{verdict: GraphReplayVerdict{accepted: totals[0] <= max_losses and totals[2] <= max_losses,
                                                            retained_losses: totals[0], retained_wins: totals[1],
                                                            current_losses: totals[2], current_wins: totals[3]},
                               outcomes: outcomes}
