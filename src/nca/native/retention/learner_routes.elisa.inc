# The versions that serve a learner's routes: adding them, gating a change, and consolidating
# a route's behaviour into fitted parameters.
include "./learner.elisa.inc"

# How a consolidation ended: refused by the gate, taken into use, or declined by the fitting library.
enum Consolidating:
    Refused
    Installed
    Declined

struct Consolidated:
    ending: Consolidating
    version: i64
    examples: i64
    verdict: Verdict

extend Native:
    public:
        # The answers a route's current version gives to packed inputs, for a fitting library to learn
        # from: one after another, with unused room behind the last.
        struct Taught:
            answers: darray[u8]
            ends: darray[i64]

        def taught(versions: Versions, places: view[i64], route: i64, inputs: view[u8], input_ends: view[i64], capacity: i64, confidence: f64) -> Taught error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            answers: mutable darray[u8] = [0 for _ in 0..<capacity.usize() * input_ends.len]
            ends: mutable darray[i64] = [0 for _ in input_ends]
            _ = |answers, ends|
                owners: darray[i64] = [route for _ in input_ends]
                cases: darray[i64] = [case.i64() for case in 0..<input_ends.len]
                asked = RetainedCases{inputs: inputs, input_ends: input_ends, labels: inputs[0:0], label_ends: input_ends[0:0], baseline: inputs[0:0]}
                try record_answers(versions, places, owners[:], asked, cases[:], route, capacity, confidence, answers[:], ends[:]) can Global{Read,Write}
            Taught{answers: answers, ends: ends}

        # The parameters the fitting library of VERSION learns from inputs and answers, or null if it declines.
        def learned(versions: Versions, version: i64, inputs: view[u8], input_ends: view[i64], answers: Taught&) -> darray[u8]? error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for _ in 0..<FittingAttempts |room: mutable darray[u8] = [0 for _ in 0..<FirstParameterRoom]|:
                written = try fitted_bytes((try library_names(versions.paths, versions.ends))[version], inputs, input_ends, answers.answers[0:answers.ends[answers.ends.count - 1].usize()], answers.ends[:], room[:]) can Global{Read,Write}
                return null if written < 0
                if written.usize() <= room.count:
                    room.resize(written.usize())
                    return room
                room.resize(written.usize())
            raise EpisodeError.InvalidResponse

        # One answer of a version: its length, or nought where it abstains.
        def replied(versions: Versions, version: i64, input: view[u8], output: mutable view[u8], confidence: f64) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            answered: i64 = |output|
                length: i64? = |output|
                    libraries: Libraries =
                        names: darray[cstr] = try version_names(versions)
                        with_step(unopened(names, versions), version) can Global{Read,Write}
                    if libraries.steps[version] is expert:
                        reply: Reply = invoke(expert, input[0:0], input, output, 0, output.len, 0, 0)
                        reply.length if reply.length <= 0 or reply.confidence >= confidence else 0
                    else:
                        null
                raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
                get length else raise EpisodeError.Unavailable
            raise EpisodeError.InvalidResponse if answered < 0
            answered

    private:
        const FirstParameterRoom: usize = 4096
        # A fitting library names the room it needs once, and again only if it breaks its word.
        const FittingAttempts: usize = 2

module LearnerRoutes:
    private:
        def entered(versions: mutable VersionTable&, path: view[u8], kind: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            versions.paths.extend(path)
            versions.ends.push(versions.paths.count.i64())
            versions.spans.push(-1)
            versions.spans.push(-1)
            versions.kinds.push(kind)
            versions.kinds.count.i64() - 1

        def path_of(versions: VersionTable&, version: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            versions.paths[(versions.ends[version - 1].usize() if version > 0 else 0):versions.ends[version].usize()].clone()

        # A place for a version the library numbered FITTER fits: one no longer used, or a new one.
        def slot(versions: mutable VersionTable&, fitter: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            for version in 0..<versions.kinds.count:
                return version.i64() if versions.kinds[version] == fitter and versions.spans[2 * version] < 0
            path: darray[u8] = path_of(versions, fitter.usize())
            entered(versions, path[:], fitter)

        def live_bytes(versions: VersionTable&) -> i64 can[Abort.Panic]:
            (total + versions.spans[2 * version + 1] - versions.spans[2 * version] for version in 0..<versions.kinds.count with total: i64 = 0)

        # Parameters take a fresh span at the end. Once retired ones fill half the room, the rest move together.
        def placed(versions: mutable VersionTable&, version: i64, parameters: view[u8]) -> void error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            if versions.parameters.count.i64() > 2 * live_bytes(versions):
                catch Native::compact_parameters(versions.spans[:], versions.parameters[:]):
                    used: versions.parameters.resize(used.usize())
                    error reason: raise LearnerParts::failed(reason)
            versions.spans[2 * version] <- versions.parameters.count.i64()
            versions.parameters.extend(parameters)
            versions.spans[2 * version + 1] <- versions.parameters.count.i64()

        def retired(versions: mutable VersionTable&, routes: RouteTable&) -> void can[Abort.Panic]:
            for version in 0..<versions.kinds.count |versions|:
                continue if versions.kinds[version] < 0 or LearnerParts::is_serving(routes, version.i64())
                versions.spans[2 * version] <- -1
                versions.spans[2 * version + 1] <- -1

        def is_library(versions: VersionTable&, version: i64, kind: i64) -> bool can[Abort.Panic]:
            version >= 0 and version.usize() < versions.kinds.count and versions.kinds[version] == kind

        def has_evidence(learner: RetainedLearner&, route: usize) -> bool can[Abort.Panic]:
            learner.routes.lost[route] == 0 and (any owner in learner.evidence.owners where owner == route.i64())

        # Replay the evidence of every route CANDIDATES changes, and install them if asked and accepted.
        def replayed(learner: mutable RetainedLearner&, candidates: view[i64], max_losses: i64, install: bool) -> Verdict error[LearnerError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise LearnerError.Setting if max_losses < 0
            raise LearnerError.Evidence if any route in 0..<candidates.len where candidates[route] >= 0 and not has_evidence(learner, route)
            row: mutable i64[3] = []
            replaying = Replaying{capacity: learner.settings.answer_bytes, confidence: learner.settings.confidence, max_losses: max_losses, install: install}
            catch Native::replay(LearnerParts::lent(&learner.versions), learner.routes.places[:], candidates, learner.evidence.owners[:], LearnerParts::cases_of(&learner.evidence), replaying, learner.known[:], learner.outcomes[:], learner.routes.tallies[:], row[:]) can Global{Read,Write}:
                _: Verdict{accepted: row[0] == 1, cases: row[1], calls: row[2]}
                error reason: raise LearnerParts::failed(reason)

        # The inputs of the named cases, or with none named of all the route's experience.
        def examples(learner: RetainedLearner&, route: i64, cases: view[i64]) -> (inputs: darray[u8], ends: darray[i64]) error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            numbers: darray[i64] = [learner.experience.numbers[place] for place in 0..<learner.experience.numbers.count if learner.experience.owners[place] == route] if cases.len == 0 else cases.clone()
            raise LearnerError.Few if numbers.count == 0
            for number in numbers |inputs: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> (inputs, ends):
                if LearnerParts::place_of(&learner.experience, number) is place:
                    raise LearnerError.Unknown if learner.experience.owners[place] != route
                    inputs.extend(LearnerParts::input_of(&learner.experience, place))
                elif LearnerParts::place_of(&learner.evidence, number) is place:
                    raise LearnerError.Unknown if learner.evidence.owners[place] != route
                    inputs.extend(LearnerParts::input_of(&learner.evidence, place))
                else:
                    raise LearnerError.Unknown
                ends.push(inputs.count.i64())

        # What a fitting library learned from so many examples, or no parameters where it declined.
        struct Lesson:
            examples: i64
            parameters: darray[u8]?

        def distilled(learner: RetainedLearner&, route: i64, fitter: i64, inputs: view[u8], ends: view[i64]) -> darray[u8]? error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            answers: Native::Taught = try Native::taught(LearnerParts::lent(&learner.versions), learner.routes.places[:], route, inputs, ends, learner.settings.answer_bytes, learner.settings.confidence) can Global{Read,Write}
            try Native::learned(LearnerParts::lent(&learner.versions), fitter, inputs, ends, &answers) can Global{Read,Write}

        # What the library numbered FITTER learns from the route's own answers to its cases.
        def studied(learner: RetainedLearner&, route: i64, fitter: i64, cases: view[i64]) -> Lesson error[LearnerError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            given = try examples(learner, route, cases)
            catch distilled(learner, route, fitter, given.inputs[:], given.ends[:]) can Global{Read,Write}:
                parameters: Lesson{examples: given.ends.count.i64(), parameters: parameters}
                error reason: raise LearnerParts::failed(reason)

        # Gate one route's new version, whose parameters stay only if it is taken into use.
        def tried(learner: mutable RetainedLearner&, route: i64, version: i64, max_losses: i64) -> Verdict error[LearnerError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            candidates: darray[i64] = [version if index.i64() == route else -1 for index in 0..<learner.routes.lost.count]
            catch replayed(learner, candidates[:], max_losses, true) can Global{Read,Write}:
                verdict:
                    retired(&learner.versions, &learner.routes)
                    verdict
                error reason:
                    retired(&learner.versions, &learner.routes)
                    raise reason

    public:
        # Add a library to the versions routes may name, or as one that fits versions. The path ends in a zero byte.
        def registered(learner: mutable RetainedLearner&, path: view[u8], fits: bool) -> i64 error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Shape if path.len < 2 or path[path.len - 1] != 0 or (any byte in path[0:path.len - 1] where byte == 0)
            kind = LearnerParts::FittingLibrary if fits else LearnerParts::ExpertLibrary
            for version in 0..<learner.versions.kinds.count:
                known: darray[u8] = path_of(&learner.versions, version)
                return version.i64() if learner.versions.kinds[version] == kind and known.count == path.len and (all index in 0..<path.len where known[index] == path[index])
            entered(&learner.versions, path, kind)

        # Add a route served by a version and judged by a library, or by equal bytes where JUDGE is -1.
        def routed(learner: mutable RetainedLearner&, version: i64, judge: i64) -> i64 error[LearnerError] can[Memory.Allocate, Abort.Panic]:
            raise LearnerError.Unknown if not LearnerParts::is_version(&learner.versions, version) or (judge != -1 and not is_library(&learner.versions, judge, LearnerParts::ExpertLibrary))
            learner.routes.places.push(version)
            learner.routes.places.push(judge)
            learner.routes.lost.push(0)
            learner.routes.screened.push(0)
            for _ in 0..<4 |learner|:
                learner.routes.tallies.push(0)
            learner.routes.lost.count.i64() - 1

        # Whether each named route may take the version named with it: none may lose more than MAX_LOSSES
        # of the cases the trusted version got right, nor of those its current version does.
        def gated(learner: mutable RetainedLearner&, routes: view[i64], versions: view[i64], max_losses: i64, install: bool) -> Verdict error[LearnerError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise LearnerError.Shape if routes.len == 0 or versions.len != routes.len
            raise LearnerError.Unknown if (any route in routes where not LearnerParts::is_route(&learner.routes, route)) or (any version in versions where not LearnerParts::is_version(&learner.versions, version))
            candidates: darray[i64] =
                for index, route in routes.enumerate() |candidates: mutable darray[i64] = [-1 for _ in learner.routes.lost]| -> candidates:
                    raise LearnerError.Shape if candidates[route] >= 0
                    candidates[route] <- versions[index]
            verdict = try replayed(learner, candidates[:], max_losses, install) can Global{Read,Write}
            retired(&learner.versions, &learner.routes) if install and verdict.accepted
            verdict

        # Fit a version to what a route answers now, with no label, and take it into use if the gate admits it.
        def consolidated(learner: mutable RetainedLearner&, route: i64, fitter: i64, cases: view[i64], max_losses: i64) -> Consolidated error[LearnerError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise LearnerError.Unknown if not LearnerParts::is_route(&learner.routes, route) or not is_library(&learner.versions, fitter, LearnerParts::FittingLibrary)
            raise LearnerError.Setting if max_losses < 0
            raise LearnerError.Evidence if not has_evidence(learner, route.usize())
            lesson: Lesson = try studied(learner, route, fitter, cases) can Global{Read,Write}
            parameters: darray[u8] = get lesson.parameters else return Consolidated{ending: Consolidating.Declined, version: -1, examples: lesson.examples, verdict: Verdict{accepted: false, cases: 0, calls: 0}}
            version = slot(&learner.versions, fitter)
            try placed(&learner.versions, version, parameters[:])
            verdict = try tried(learner, route, version, max_losses) can Global{Read,Write}
            Consolidated{ending: Consolidating.Installed if verdict.accepted else Consolidating.Refused, version: version if verdict.accepted else -1, examples: lesson.examples, verdict: verdict}

        # A route's version, its evidence and experience, then its losses and wins in the last gate
        # that changed it, against the trusted version and against the current one.
        def standing(learner: RetainedLearner&, route: i64) -> i64[7] error[LearnerError] can[Abort.Panic]:
            raise LearnerError.Unknown if not LearnerParts::is_route(&learner.routes, route)
            evidence = (count + 1 for owner in learner.evidence.owners if owner == route with count: i64 = 0)
            experience = (count + 1 for owner in learner.experience.owners if owner == route with count: i64 = 0)
            first = 4 * route.usize()
            [learner.routes.places[2 * route], evidence, experience, learner.routes.tallies[first], learner.routes.tallies[first + 1], learner.routes.tallies[first + 2], learner.routes.tallies[first + 3]]

        # An ending as callers without enumerations read it.
        def ending_of(ending: Consolidating) -> i64:
            match ending:
                Consolidating.Refused: 0
                Consolidating.Installed: 1
                Consolidating.Declined: -1

        # What a route answers to an input: the answer's length, or nought where it abstains.
        def answered(learner: RetainedLearner&, route: i64, input: view[u8], output: mutable view[u8]) -> i64 error[LearnerError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise LearnerError.Unknown if not LearnerParts::is_route(&learner.routes, route)
            raise LearnerError.Shape if input.len == 0 or output.len == 0
            catch Native::replied(LearnerParts::lent(&learner.versions), learner.routes.places[2 * route], input, output, learner.settings.confidence) can Global{Read,Write}:
                length: length
                error reason: raise LearnerParts::failed(reason)
