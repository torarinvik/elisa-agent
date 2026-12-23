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
        # The length of an expert's answer to a case: nought where it abstains, -1 where
        # the answer breaks its contract.
        def answer_length(expert: ExpertStep, input: view[u8], answer: mutable view[u8], confidence: f64) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires input.len > 0 and answer.len > 0
            reply: Reply = invoke(expert, input[0:0], input, answer, 0, answer.len, 0, 0)
            if reply.length < 0 or reply.length.usize() > answer.len:
                -1
            elif reply.confidence >= confidence:
                reply.length
            else:
                0

        def check_recording(libraries: usize, routes: view[i64], owners: view[i64], retained: RetainedCases, cases: view[i64], route: i64, capacity: i64, confidence: f64, answer_ends: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                capacity <= 0 or not (confidence >= 0.0 and confidence <= 1.0) or routes.len % ReplayColumns != 0 or answer_ends != cases.len
                any route in 0..<routes.len / ReplayColumns where not is_library(routes[ReplayColumns * route], libraries)
            try check_packed(retained.inputs, retained.input_ends)
            raise EpisodeError.InvalidObservation if:
                owners.len != retained.input_ends.len
                any owner in owners where owner < 0 or owner.usize() >= routes.len / ReplayColumns
                any case in cases where case < 0 or case.usize() >= owners.len or (route >= 0 and owners[case] != route)

        def recorded(recording: Recording, length: i64) -> Recording:
            Recording{cases: recording.cases + 1, answered: recording.answered + (1 if length > 0 else 0), bytes: recording.bytes + length}

        # Whether a library answers each recorded case as it was recorded, abstaining where the
        # recording has no answer: 1 if so, 0 if not, -1 where an answer breaks its contract.
        def reproduces(expert: ExpertStep, retained: RetainedCases, cases: view[i64], answers: view[u8], answer_ends: view[i64], scratch: mutable view[u8], confidence: f64) -> i64 can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for position in 0..<cases.len |scratch, verdict: mutable i64 = 1| -> verdict:
                verdict <-
                    length: i64 = answer_length(expert, packed_piece(retained.inputs, retained.input_ends, cases[position].usize()), scratch, confidence)
                    recorded: view[u8] = answers[(answer_ends[position - 1].usize() if position > 0 else 0):answer_ends[position].usize()]
                    if length < 0:
                        -1
                    elif length.usize() == recorded.len and same_bytes(scratch[0:recorded.len], recorded):
                        1
                    else:
                        0
                break if verdict != 1

        # The first of `options` that reproduces the recording, or -1 where none does.
        def first_reproducing(versions: Versions, options: view[i64], retained: RetainedCases, cases: view[i64], answers: view[u8], answer_ends: view[i64], capacity: i64, confidence: f64) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            chosen, failure =
                names: darray[cstr] = try version_names(versions)
                for option in options |scratch: mutable darray[u8] = [0 for _ in 0..<capacity], libraries: mutable Libraries = unopened(names, versions), chosen: mutable i64 = -1, failure: mutable Failure = Failure.None| -> (chosen, failure):
                    can Global{Read,Write}:
                        libraries <- with_step(libraries, option)
                    if libraries.steps[option] is expert:
                        verdict: i64 = reproduces(expert, retained, cases, answers, answer_ends, scratch[0:scratch.count], confidence)
                        chosen, failure <- (option if verdict == 1 else chosen, Failure.InvalidResponse if verdict < 0 else Failure.None)
                    else:
                        failure <- Failure.Unavailable
                    break if chosen >= 0 or failure != Failure.None
            closed: bool = settled() can Global{Read,Write}
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
            if closed:
                chosen
            else:
                raise EpisodeError.ReleaseFailed

    public:
        # Ask each of `cases` of its route's current version and pack the answers into `answers`,
        # `answer_ends[position]` the end of the answer to `cases[position]`. `answers` must keep
        # room for one whole answer of `capacity` bytes before every case; ResourceLimit otherwise.
        # With `route` not negative, every case must be that route's.
        def record_answers(versions: Versions, routes: view[i64], owners: view[i64], retained: RetainedCases, cases: view[i64], route: i64, capacity: i64, confidence: f64, answers: mutable view[u8], answer_ends: mutable view[i64]) -> Recording error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            names: darray[cstr] = try version_names(versions)
            try check_recording(names.count, routes, owners, retained, cases, route, capacity, confidence, answer_ends.len)
            recording, failure =
                for position in 0..<cases.len |answers, answer_ends, libraries: mutable Libraries = unopened(names, versions), recording: mutable Recording = Recording{cases: 0, answered: 0, bytes: 0}, failure: mutable Failure = Failure.None| -> (recording, failure):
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

        # Consolidate a route by selection: record what its current version answers on `cases`, take
        # the first of `options` that reproduces every recorded answer, and replay it as a proposal
        # for the route, installed where `replaying` asks and the gate admits it. Returns the library
        # taken, or -1 where no option reproduces the recording and nothing is replayed; `verdict`
        # receives the proposal's acceptance, cases and calls.
        def consolidate_selected(versions: Versions, routes: mutable view[i64], owners: view[i64], retained: RetainedCases, replaying: Replaying, known: mutable view[u8], outcomes: mutable view[u8], tallies: mutable view[i64], verdict: mutable view[i64], route: i64, options: view[i64], cases: view[i64], answers: mutable view[u8], answer_ends: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if:
                route < 0 or route.usize() >= routes.len / ReplayColumns or verdict.len != ReplayVerdictColumns or options.len == 0
                any option in options where not is_library(option, versions.ends.len)
            _ = try record_answers(versions, routes, owners, retained, cases, route, replaying.capacity, replaying.confidence, answers, answer_ends) can Global{Read,Write}
            chosen: i64 = try first_reproducing(versions, options, retained, cases, answers, answer_ends, replaying.capacity, replaying.confidence) can Global{Read,Write}
            if chosen < 0:
                for column in 0..<verdict.len |verdict|:
                    verdict[column] <- 0
            else:
                candidates: darray[i64] = [chosen if index == route.usize() else -1 for index in 0..<routes.len / ReplayColumns]
                _ = try replay(versions, routes, candidates[0:candidates.count], owners, retained, replaying, known, outcomes, tallies, verdict) can Global{Read,Write}
            chosen
