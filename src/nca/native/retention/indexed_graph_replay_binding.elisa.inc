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

def replay_indexed_graphs(current: ReplayGraph, candidate: ReplayGraph, location: IndexedGraphLocation, references: darray[sview], baseline: view[u8], scratch_bytes: usize, max_losses: i64) -> IndexedGraphReplay error[IndexedGraphBindingError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    source = IndexedGraphCases{path: location.path, channel: location.channel, references: references[:],
                               inputs: location.inputs, labels: location.labels, directory_bytes: location.directory_bytes,
                               page_bytes: location.page_bytes, page_cases: location.page_cases}
    scratch: mutable darray[u8] = [0 for _ in 0..<scratch_bytes]
    can IndexedPages::GraphReplayProjection with PythonGraphReplayProjection():
        catch IndexedPages::replay_projected_indexed_graphs(current, candidate, source, baseline, scratch[:], max_losses) can Global{Read,Write}:
            completed:
                return completed
            error failure:
                match failure:
                    IndexedGraphReplayError.InvalidRequest:
                        raise IndexedGraphBindingError.InvalidRequest
                    IndexedGraphReplayError.MissingRecord(index):
                        raise IndexedGraphBindingError.MissingRecord(index)
                    IndexedGraphReplayError.EmptyPayload:
                        raise IndexedGraphBindingError.EmptyPayload
                    IndexedGraphReplayError.Storage(reason):
                        raise IndexedGraphBindingError.Storage(reason.i64() + 1)
                    IndexedGraphReplayError.Execution(reason):
                        raise IndexedGraphBindingError.Execution(reason.i64() + 1)
