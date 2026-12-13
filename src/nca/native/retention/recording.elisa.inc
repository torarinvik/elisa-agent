# Recording what routes' current versions answer on retained cases (§43.10).
#
# Consolidation fits a compact version to a route's own behaviour, so it needs
# no new labels: each chosen case is asked of its route's current version with no
# previous output, and the answer's bytes are packed after those before it. A
# case with no answer, or one whose chance is below the confidence asked for,
# records no bytes. Nothing is judged and nothing known of the versions changes.

# What a recording wrote: the cases asked, those that were answered, and the answers' bytes.
struct Recording:
    cases: i64
    answered: i64
    bytes: i64

extend Native:
    private:
        def check_recording(libraries: usize, routes: view[i64], owners: view[i64], retained: RetainedCases, cases: view[i64], route: i64, capacity: i64, confidence: f64, answer_ends: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if capacity <= 0 or not (confidence >= 0.0 and confidence <= 1.0) or routes.len % ReplayColumns != 0 or answer_ends != cases.len
            raise EpisodeError.InvalidContract if any route in 0..<routes.len / ReplayColumns where not is_library(routes[ReplayColumns * route], libraries)
            try check_packed(retained.inputs, retained.input_ends)
            raise EpisodeError.InvalidObservation if owners.len != retained.input_ends.len
            raise EpisodeError.InvalidObservation if any owner in owners where owner < 0 or owner.usize() >= routes.len / ReplayColumns
            raise EpisodeError.InvalidObservation if any case in cases where case < 0 or case.usize() >= owners.len or (route >= 0 and owners[case] != route)

        def recorded(recording: Recording, length: i64) -> Recording:
            Recording{cases: recording.cases + 1, answered: recording.answered + (1 if length > 0 else 0), bytes: recording.bytes + length}

    public:
        # Ask each of `cases` of its route's current version and pack the answers into `answers`,
        # `answer_ends[position]` the end of the answer to `cases[position]`. `answers` must keep
        # room for one whole answer of `capacity` bytes before every case; ResourceLimit otherwise.
        # With `route` not negative, every case must be that route's.
        def record_answers(paths: view[u8], library_ends: view[i64], routes: view[i64], owners: view[i64], retained: RetainedCases, cases: view[i64], route: i64, capacity: i64, confidence: f64, answers: mutable view[u8], answer_ends: mutable view[i64]) -> Recording error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            names: darray[cstr] = try library_names(paths, library_ends)
            try check_recording(names.count, routes, owners, retained, cases, route, capacity, confidence, answer_ends.len)
            recording, failure =
                for position in 0..<cases.len |answers, answer_ends, libraries: mutable Libraries = Libraries{names: names, steps: [null for _ in library_ends], judges: [null for _ in library_ends]}, recording: mutable Recording = Recording{cases: 0, answered: 0, bytes: 0}, failure: mutable Failure = Failure.None| -> (recording, failure):
                    failure <-
                        case: usize = cases[position].usize()
                        version: i64 = routes[ReplayColumns * owners[case].usize()]
                        can Global{Read,Write}:
                            libraries <- with_step(libraries, version)
                        if answers.len - recording.bytes.usize() < capacity.usize():
                            Failure.ResourceLimit
                        elif libraries.steps[version] is expert:
                            input: view[u8] = retained.inputs[(retained.input_ends[case - 1].usize() if case > 0 else 0):retained.input_ends[case].usize()]
                            reply: Reply = invoke(expert, input[0:0], input, answers, recording.bytes.usize(), capacity.usize(), 0, 0)
                            recording <- recorded(recording, reply.length if reply.length > 0 and reply.confidence >= confidence else 0)
                            answer_ends[position] <- recording.bytes
                            Failure.InvalidResponse if reply.length < 0 else Failure.None
                        else:
                            Failure.Unavailable
                    break if failure != Failure.None
            closed: bool = settled() can Global{Read,Write}
            raise EpisodeError.ResourceLimit if failure == Failure.ResourceLimit
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
            if closed:
                recording
            else:
                raise EpisodeError.ReleaseFailed
