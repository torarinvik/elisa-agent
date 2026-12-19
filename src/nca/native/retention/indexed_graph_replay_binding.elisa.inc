include "./indexed_graph_replay.elisa.inc"

extern PyEval_SaveThread() -> void&
extern PyEval_RestoreThread(thread: void&) -> void

handler static PythonGraphReplayProjection() for IndexedPages::GraphReplayProjection:
    def read(source: IndexedGraphCases&, first: usize, stop: usize, input_ends: mutable view[i64], label_ends: mutable view[i64]) -> PayloadColumns error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
        # The generated binding keeps the borrowed inputs alive. Only file
        # projection runs unlocked. Expert loading uses the interpreter lock.
        thread: void& = PyEval_SaveThread()
        defer block:
            PyEval_RestoreThread(thread)
        try IndexedPages::lookup_columns(source.path, source.channel, source.references[first:stop], source.inputs, source.labels, input_ends, label_ends, source.directory_bytes, source.page_bytes) can Global{Read,Write}

struct IndexedGraphLocation:
    path: cstr
    channel: view[u8]
    inputs: PayloadWindow
    labels: PayloadWindow
    directory_bytes: usize
    page_bytes: usize
    page_cases: usize

error IndexedGraphBindingError:
    InvalidRequest
    MissingRecord(index: usize)
    EmptyPayload
    Storage(code: i64)
    Execution(code: i64)
    Preparation(code: i64)

def indexed_binding_error(failure: IndexedGraphReplayError) -> IndexedGraphBindingError:
    match failure:
        IndexedGraphReplayError.InvalidRequest:
            return IndexedGraphBindingError.InvalidRequest
        IndexedGraphReplayError.MissingRecord(index):
            return IndexedGraphBindingError.MissingRecord(index)
        IndexedGraphReplayError.EmptyPayload:
            return IndexedGraphBindingError.EmptyPayload
        IndexedGraphReplayError.Storage(reason):
            return IndexedGraphBindingError.Storage(reason.i64() + 1)
        IndexedGraphReplayError.Execution(reason):
            return IndexedGraphBindingError.Execution(reason.i64() + 1)
        IndexedGraphReplayError.Preparation(reason):
            return IndexedGraphBindingError.Preparation(reason.i64() + 1)

def indexed_graph_source[@refs](location: IndexedGraphLocation, references: view[sview] @refs) -> IndexedGraphCases:
    IndexedGraphCases{path: location.path, channel: location.channel, references: references,
                      inputs: location.inputs, labels: location.labels, directory_bytes: location.directory_bytes,
                      page_bytes: location.page_bytes, page_cases: location.page_cases}

def replay_indexed_graphs(current: ReplayGraph, candidate: ReplayGraph, location: IndexedGraphLocation, references: darray[sview], baseline: view[u8], scratch_bytes: usize, max_losses: i64) -> IndexedGraphReplay error[IndexedGraphBindingError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    source = indexed_graph_source(location, references[:])
    scratch: mutable darray[u8] = [0 for _ in 0..<scratch_bytes]
    can IndexedPages::GraphReplayProjection with PythonGraphReplayProjection():
        catch IndexedPages::replay_projected_indexed_graphs(current, candidate, source, baseline, scratch[:], max_losses) can Global{Read,Write}:
            completed:
                return completed
            error failure:
                raise indexed_binding_error(failure)

struct IndexedGraphAdmissionBytes:
    verdict: GraphReplayVerdict
    outcomes: darray[u8]
    program: darray[u8]

# CPython borrows native-endian i64 words from these bytes on later calls.
# Keep the typed tape in the standalone Elisa interface.
def admitted_tape_bytes(words: view[i64]) -> darray[u8] error[IndexedGraphBindingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    return [] if words.len == 0
    raise IndexedGraphBindingError.InvalidRequest if words.len > 0x7FFFFFFFFFFFFFFF.usize() / 8
    bytes: mutable darray[u8] = [0 for _ in 0..<(words.len * 8)]
    _ = memcpy((&bytes[0]).cast[mutable void&], (&words[0]).cast[void&], bytes.count)
    bytes

def admit_indexed_graph(current: ReplayGraph, proposal: IndexedGraphProposal, location: IndexedGraphLocation, references: darray[sview], baseline: view[u8], scratch_bytes: usize, max_losses: i64) -> IndexedGraphAdmissionBytes error[IndexedGraphBindingError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    source = indexed_graph_source(location, references[:])
    scratch: mutable darray[u8] = [0 for _ in 0..<scratch_bytes]
    can IndexedPages::GraphReplayProjection with PythonGraphReplayProjection():
        catch IndexedPages::admit_projected_graph(current, proposal, source, baseline, scratch[:], max_losses) can Global{Read,Write}:
            completed:
                program: darray[u8] = try admitted_tape_bytes(completed.program[:])
                return IndexedGraphAdmissionBytes{verdict: completed.verdict, outcomes: completed.outcomes, program: program}
            error failure:
                raise indexed_binding_error(failure)
