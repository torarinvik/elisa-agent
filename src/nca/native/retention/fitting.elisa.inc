# Consolidating a route by fitting (§43.10): a learner fits parameters to what the route's
# current version answers, and the fitted version is gated like any other candidate.
#
# A learner is a library that exports `nca_fit_v1` and `nca_fitted_step_v1` (see
# abi/expert_abi.elisa). The version it fits lives in a slot of the versions, named by
# the learner's path and plain until it is fitted; its parameters go into the free room of
# the parameter arena. Only an accepted and installed candidate keeps its span: a refused
# one leaves its slot plain and its room free again.

# Where a fit goes: the version slot that becomes the candidate, and the arena's free room.
struct Fitting:
    slot: i64
    room_first: i64
    room_stop: i64

# What a fit did: `status` is one of FittedStatus, and `bytes` the parameters written, or the
# room a learner asked for when there was too little.
struct Fitted:
    status: i64
    bytes: i64

module FittedStatus:
    public:
        # The candidate was fitted and replayed; the verdict says whether it was accepted.
        const Replayed: i64 = 0
        # The learner could not fit the recording; nothing was replayed.
        const Declined: i64 = 1
        # The learner needs more room than was free; nothing was replayed.
        const NeedsRoom: i64 = 2

extend Native:
    private:
        def check_fitting(versions: Versions, routes: view[i64], route: i64, fitting: Fitting, verdict: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if route < 0 or route.usize() >= routes.len / ReplayColumns or verdict != ReplayVerdictColumns
            raise EpisodeError.InvalidContract if not is_library(fitting.slot, versions.ends.len) or versions.spans[2 * fitting.slot] != PlainVersion
            raise EpisodeError.InvalidContract if fitting.room_first < 0 or fitting.room_first > fitting.room_stop or fitting.room_stop.usize() > versions.parameters.len
            # The slot is free: no route answers or judges with it.
            raise EpisodeError.InvalidContract if any place in routes where place == fitting.slot

        # The chosen cases' inputs, packed in their order.
        def gathered_inputs(retained: RetainedCases, cases: view[i64]) -> (inputs: darray[u8], ends: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for case in cases |inputs: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> (inputs, ends):
                inputs <- inputs.extend(packed_piece(retained.inputs, retained.input_ends, case.usize()))
                ends <- ends.push(inputs.count.i64())

        effect ParameterFit:
            def fit(inputs: view[u8], input_ends: view[i64], answers: view[u8], answer_ends: view[i64], room: mutable view[u8]) -> i64

        handler static LibraryLearner(entry: void&) for ParameterFit:
            def fit(inputs: view[u8], input_ends: view[i64], answers: view[u8], answer_ends: view[i64], room: mutable view[u8]) -> i64:
                # An empty span points at the inputs; its length says it is empty.
                answer_bytes: u8& = &answers[0] if answers.len > 0 else &inputs[0]
                room_bytes: u8& = &room[0] if room.len > 0 else &inputs[0]
                entry.call_as[fn(u8&, usize, i64&, usize, u8&, usize, i64&, usize, u8&, usize) -> i64](&inputs[0], inputs.len, &input_ends[0], input_ends.len, answer_bytes, answers.len, &answer_ends[0], answer_ends.len, room_bytes, room.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # Declining a fit is distinct from an unavailable learner. Settle the
        # library before returning either outcome, including on a resize request.
        def fitted_bytes(path: cstr, inputs: view[u8], input_ends: view[i64], answers: view[u8], answer_ends: view[i64], room: mutable view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires inputs.len > 0 and input_ends.len > 0 and answer_ends.len == input_ends.len
            if (load(path, "nca_fit_v1") can Global{Read,Write}) is learner:
                can ParameterFit with LibraryLearner(learner.step):
                    return try fit_recording(inputs, input_ends, answers, answer_ends, room) can Global{Read,Write}
            _ = settled() can Global{Read,Write}
            raise EpisodeError.Unavailable

        def fit_recording(inputs: view[u8], input_ends: view[i64], answers: view[u8], answer_ends: view[i64], room: mutable view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, ParameterFit]:
            written: i64 = ParameterFit.fit(inputs, input_ends, answers, answer_ends, room)
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            written if written >= -1 else -1

    public:
        # Move every fitted version's parameters to the front of the arena, in version order, and
        # give the bytes they take: the rest of the arena is free room again.
        def compact_parameters(spans: mutable view[i64], arena: mutable view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try check_spans(spans[0:spans.len], arena.len)
            moved: (bytes: darray[u8], firsts: darray[i64]) =
                for version in 0..<spans.len / 2 |bytes: mutable darray[u8] = [], firsts: mutable darray[i64] = []| -> (bytes, firsts):
                    first: i64 = spans[2 * version]
                    firsts <- firsts.push(bytes.count.i64() if first != PlainVersion else PlainVersion)
                    bytes <- bytes.extend(arena[first.usize():spans[2 * version + 1].usize()]) if first != PlainVersion
            for version in 0..<spans.len / 2 |spans|:
                length: i64 = spans[2 * version + 1] - spans[2 * version]
                spans[2 * version] <- moved.firsts[version]
                spans[2 * version + 1] <- moved.firsts[version] + length if moved.firsts[version] != PlainVersion else PlainVersion
            for index, byte in moved.bytes.enumerate() |arena|:
                arena[index] <- byte
            moved.bytes.count.i64()

        # Consolidate a route by fitting: record what its current version answers on `cases`, have
        # the learner named by `fitting.slot` fit parameters to the recording in the arena's free
        # room, and replay the fitted version as a proposal for the route, installed where
        # `replaying` asks and the gate admits it. An accepted and installed candidate's span is
        # written to `spans`; `verdict` receives the proposal's acceptance, cases and calls.
        def consolidate_fitted(paths: view[u8], ends: view[i64], spans: mutable view[i64], arena: mutable view[u8], routes: mutable view[i64], owners: view[i64], retained: RetainedCases, replaying: Replaying, known: mutable view[u8], outcomes: mutable view[u8], tallies: mutable view[i64], verdict: mutable view[i64], route: i64, fitting: Fitting, cases: view[i64], answers: mutable view[u8], answer_ends: mutable view[i64]) -> Fitted error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if cases.len == 0
            try check_fitting(Versions{paths: paths, ends: ends, parameters: arena[0:arena.len], spans: spans[0:spans.len]}, routes, route, fitting, verdict.len)
            _ = try record_answers(Versions{paths: paths, ends: ends, parameters: arena[0:arena.len], spans: spans[0:spans.len]}, routes, owners, retained, cases, route, replaying.capacity, replaying.confidence, answers, answer_ends) can Global{Read,Write}
            written: i64 = |arena|
                path: cstr = (try library_names(paths, ends))[fitting.slot]
                recorded: view[u8] = answers[0:answer_ends[answer_ends.len - 1].usize()]
                # The validated prefix already has the exact offsets the learner expects.
                if all index in 0..<cases.len where cases[index] == index.i64():
                    ends: view[i64] = retained.input_ends[:cases.len]
                    try fitted_bytes(path, retained.inputs[:ends[ends.len - 1].usize()], ends, recorded, answer_ends[:], arena[fitting.room_first.usize():fitting.room_stop.usize()]) can Global{Read,Write}
                else:
                    gathered: (inputs: darray[u8], ends: darray[i64]) = gathered_inputs(retained, cases)
                    try fitted_bytes(path, gathered.inputs[:], gathered.ends[:], recorded, answer_ends[:], arena[fitting.room_first.usize():fitting.room_stop.usize()]) can Global{Read,Write}
            room: i64 = fitting.room_stop - fitting.room_first
            if written < 0 or written > room:
                for column in 0..<verdict.len |verdict|:
                    verdict[column] <- 0
                Fitted{status: FittedStatus::Declined if written < 0 else FittedStatus::NeedsRoom, bytes: written if written > room else 0}
            else:
                spans[2 * fitting.slot] <- fitting.room_first
                spans[2 * fitting.slot + 1] <- fitting.room_first + written
                candidates: darray[i64] = [fitting.slot if index == route.usize() else -1 for index in 0..<routes.len / ReplayColumns]
                spans[2 * fitting.slot + 1] <- |routes, known, outcomes, tallies, verdict, spans|
                    kept: bool = (try replay(Versions{paths: paths, ends: ends, parameters: arena[0:arena.len], spans: spans[0:spans.len]}, routes, candidates[0:candidates.count], owners, retained, replaying, known, outcomes, tallies, verdict) can Global{Read,Write}).accepted == 1 and replaying.install
                    spans[2 * fitting.slot] <- fitting.room_first if kept else PlainVersion
                    fitting.room_first + written if kept else PlainVersion
                Fitted{status: FittedStatus::Replayed, bytes: written}
