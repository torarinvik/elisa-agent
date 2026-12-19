include "../abi/numeric_wire.elisa"

# Materialize complete, strided byte rows in reusable numerical storage.
def read_f64_observations(storage: view[u8], lengths: view[i64], stride: i64, width: i64, output: mutable view[f64]) -> void error[EpisodeError] can[Abort.Panic]:
    raise EpisodeError.InvalidContract if:
        width < 1 or stride < 8 or width > stride / 8
        output.len % width.usize() != 0 or output.len / width.usize() != lengths.len
        lengths.len > storage.len / stride.usize()
    raise EpisodeError.InvalidObservation if any length in lengths where length != width * 8
    for row in 0..<lengths.len |output|:
        for column in 0..<width |output|:
            value: f64 =
                field: view[u8] =
                    first: usize = row * stride.usize() + column.usize() * 8
                    storage[first:first + 8]
                assert(field.len == 8)
                Binary64::little_endian(field) can Abort.Panic
            raise EpisodeError.InvalidObservation if value - value != 0.0
            output[row * width.usize() + column.usize()] <- value

module GraphObservations:
    public:
        struct ObservationGraphTape:
            program: view[i64]
            paths: view[u8]
            columns: view[i64]
            confidence: f64
            payload: view[u8]
            ends: view[i64]

        struct ObservationGraphBuffers:
            scratch: mutable view[u8]
            storage: mutable view[u8]
            lengths: mutable view[i64]
            choices: mutable view[i64]
            counters: mutable view[i64]

        effect Execution:
            def run(tape: ObservationGraphTape, buffers: ObservationGraphBuffers) -> void error[EpisodeError]

        handler static Prepared() for Execution:
            def run(tape: ObservationGraphTape, buffers: ObservationGraphBuffers) -> void error[EpisodeError]:
                try Native::run_prepared_graph(tape.program, tape.paths, tape.columns, tape.confidence, tape.payload, tape.ends, buffers.scratch, buffers.storage, buffers.lengths, buffers.choices, buffers.counters) can Global{Read,Write}

        handler static Mapped(map_scratch: mutable view[u8]) for Execution:
            def run(tape: ObservationGraphTape, buffers: ObservationGraphBuffers) -> void error[EpisodeError]:
                try Native::run_graph_maps(tape.program, tape.paths, tape.columns, tape.confidence, tape.payload, tape.ends, buffers.scratch, map_scratch, buffers.storage, buffers.lengths, buffers.choices, buffers.counters) can Global{Read,Write}

        def centered(tape: ObservationGraphTape, buffers: ObservationGraphBuffers, phase: mutable view[i64], stride: i64, width: i64, rows: mutable view[f64], targets: view[f64], cutoff: f64) -> darray[f64] error[EpisodeError] can[Execution, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try observations(tape, buffers, phase, stride, width, rows) can Global{Read,Write}
            direction: mutable darray[f64] = [0.0 for _ in 0..<width.usize()]
            _ = try centered_regression(rows, targets, width, cutoff, direction[:]) can[Memory.Allocate, Abort.Panic]
            direction

        def polynomial(tape: ObservationGraphTape, buffers: ObservationGraphBuffers, phase: mutable view[i64], stride: i64, width: i64, rows: mutable view[f64], targets: view[f64], max_degree: i64, max_terms: i64, precision: f64, tolerance: f64) -> PolynomialGrowth error[EpisodeError] can[Execution, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try observations(tape, buffers, phase, stride, width, rows) can Global{Read,Write}
            try grow_polynomial_projections(rows, width, targets, max_degree, max_terms, precision, tolerance) can[Memory.Allocate, Abort.Panic]

    private:
        # A successful graph stays inspectable even if decoding or fitting fails.
        def observations(tape: ObservationGraphTape, buffers: ObservationGraphBuffers, phase: mutable view[i64], stride: i64, width: i64, rows: mutable view[f64]) -> void error[EpisodeError] can[Execution, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if phase.len != 1
            phase[0] <- 0
            region graph_scratch:
                try Execution.run(tape, buffers) can Global{Read,Write}
            phase[0] <- 1
            try read_f64_observations(buffers.storage, buffers.lengths, stride, width, rows) can Abort.Panic
            phase[0] <- 2

def fit_centered_graph(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], scratch: mutable view[u8], storage: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64], phase: mutable view[i64], stride: i64, width: i64, rows: mutable view[f64], targets: view[f64], cutoff: f64) -> darray[f64] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    tape = GraphObservations::ObservationGraphTape{program: program, paths: paths, columns: columns, confidence: confidence, payload: payload, ends: ends}
    buffers = GraphObservations::ObservationGraphBuffers{scratch: scratch, storage: storage, lengths: lengths, choices: choices, counters: counters}
    can GraphObservations::Execution with GraphObservations::Prepared():
        return try GraphObservations::centered(tape, buffers, phase, stride, width, rows, targets, cutoff) can Global{Read,Write}

def fit_centered_mapped_graph(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], scratch: mutable view[u8], map_scratch: mutable view[u8], storage: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64], phase: mutable view[i64], stride: i64, width: i64, rows: mutable view[f64], targets: view[f64], cutoff: f64) -> darray[f64] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    tape = GraphObservations::ObservationGraphTape{program: program, paths: paths, columns: columns, confidence: confidence, payload: payload, ends: ends}
    buffers = GraphObservations::ObservationGraphBuffers{scratch: scratch, storage: storage, lengths: lengths, choices: choices, counters: counters}
    can GraphObservations::Execution with GraphObservations::Mapped(map_scratch):
        return try GraphObservations::centered(tape, buffers, phase, stride, width, rows, targets, cutoff) can Global{Read,Write}

def grow_polynomial_graph(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], scratch: mutable view[u8], storage: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64], phase: mutable view[i64], stride: i64, width: i64, rows: mutable view[f64], targets: view[f64], max_degree: i64, max_terms: i64, precision: f64, tolerance: f64) -> PolynomialGrowth error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    tape = GraphObservations::ObservationGraphTape{program: program, paths: paths, columns: columns, confidence: confidence, payload: payload, ends: ends}
    buffers = GraphObservations::ObservationGraphBuffers{scratch: scratch, storage: storage, lengths: lengths, choices: choices, counters: counters}
    can GraphObservations::Execution with GraphObservations::Prepared():
        return try GraphObservations::polynomial(tape, buffers, phase, stride, width, rows, targets, max_degree, max_terms, precision, tolerance) can Global{Read,Write}

def grow_polynomial_mapped_graph(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], scratch: mutable view[u8], map_scratch: mutable view[u8], storage: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64], phase: mutable view[i64], stride: i64, width: i64, rows: mutable view[f64], targets: view[f64], max_degree: i64, max_terms: i64, precision: f64, tolerance: f64) -> PolynomialGrowth error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    tape = GraphObservations::ObservationGraphTape{program: program, paths: paths, columns: columns, confidence: confidence, payload: payload, ends: ends}
    buffers = GraphObservations::ObservationGraphBuffers{scratch: scratch, storage: storage, lengths: lengths, choices: choices, counters: counters}
    can GraphObservations::Execution with GraphObservations::Mapped(map_scratch):
        return try GraphObservations::polynomial(tape, buffers, phase, stride, width, rows, targets, max_degree, max_terms, precision, tolerance) can Global{Read,Write}
