"""
Retained cases of a host's routes, the versions that serve the routes, and what is known of each current version's
answers (THEORY §43.4, §43.10). All that a replay reads or changes stays here between calls.
"""
include "../experts.elisa.inc"
include "../learning/bounds.elisa.inc"
include "./replay.elisa.inc"
include "./recording.elisa.inc"
include "./fitting.elisa.inc"
include "./sampling.elisa.inc"
include "./testing.elisa.inc"
include "../learning/version_space.elisa.inc"

error StoreError:
    # No version, learner, route or case has this number.
    Unknown
    # A case without an input or a label, or columns that do not go together.
    Shape
    # More cases than may be retained.
    Full

struct StoreTerms:
    # The most bytes of one answer, the least chance an answer needs to stand, and the most cases retained.
    capacity: i64
    confidence: f64
    most: i64

struct StoredCases:
    owners: mutable darray[i64]
    inputs: mutable darray[u8]
    input_ends: mutable darray[i64]
    labels: mutable darray[u8]
    label_ends: mutable darray[i64]
    # Whether the trusted baseline was right, what is known of the current version, and how the last candidate did.
    baseline: mutable darray[u8]
    known: mutable darray[u8]
    outcomes: mutable darray[u8]

struct StoredVersions:
    paths: mutable darray[u8]
    ends: mutable darray[i64]
    # Two for each version: where its parameters lie, or -1 for a library and for a version not in use.
    spans: mutable darray[i64]
    # The learner that fits each version, or -1 for a library.
    learners: mutable darray[i64]
    # Room for parameters, of which USED bytes are taken and UNUSED of those belong to versions no longer in use.
    room: mutable darray[u8]
    used: mutable i64
    unused: mutable i64
    # Versions not in use, in the order they came free.
    free: mutable darray[i64]

struct StoredLearners:
    paths: mutable darray[u8]
    ends: mutable darray[i64]
    # The bytes each one's last fit took.
    last: mutable darray[i64]

struct StoredRoutes:
    # Two for each route: its version, and its judge or -1.
    places: mutable darray[i64]
    tallies: mutable darray[i64]

# What one call works in, kept so that its memory serves the next.
struct StoreWork:
    row: mutable darray[i64]
    verdict: mutable i64[3]
    answers: mutable darray[u8]
    ends: mutable darray[i64]
    told: mutable darray[i64]

struct ReplayStore:
    terms: StoreTerms
    cases: mutable StoredCases
    versions: mutable StoredVersions
    learners: mutable StoredLearners
    routes: mutable StoredRoutes
    work: mutable StoreWork

module StoreParts:
    public:
        def cases_of[@store](store: ReplayStore& @store) -> RetainedCases @store:
            RetainedCases{inputs: store.cases.inputs[:], input_ends: store.cases.input_ends[:], labels: store.cases.labels[:], label_ends: store.cases.label_ends[:], baseline: store.cases.baseline[:]}

        def versions_of[@store](store: ReplayStore& @store) -> Versions @store:
            Versions{paths: store.versions.paths[:], ends: store.versions.ends[:], parameters: store.versions.room[:], spans: store.versions.spans[:]}

        def is_route(store: ReplayStore&, route: i64) -> bool:
            route >= 0 and 2 * route < store.routes.places.count.i64()

        # A library, or a fitted version in use.
        def is_version(store: ReplayStore&, version: i64) -> bool can[Abort.Panic]:
            return false if version < 0 or version >= store.versions.ends.count.i64()
            store.versions.learners[version] < 0 or store.versions.spans[2 * version] >= 0

        # Whether a route names it as its version or its judge.
        def is_serving(store: ReplayStore&, version: i64) -> bool:
            any place in store.routes.places where place == version

        def replaying(store: ReplayStore&, max_losses: i64, install: bool) -> Replaying:
            Replaying{capacity: store.terms.capacity, confidence: store.terms.confidence, max_losses: max_losses, install: install}

        # The number of a path among those listed, or -1.
        def listed(paths: view[u8], ends: view[i64], path: view[u8]) -> i64 can[Abort.Panic]:
            for place, stop in ends.enumerate():
                known: view[u8] = paths[(ends[place - 1].usize() if place > 0 else 0):stop.usize()]
                return place.i64() if known.len == path.len and (all index in 0..<path.len where known[index] == path[index])
            -1

module StoreVersions:
    private:
        def entered(store: mutable ReplayStore&, path: view[u8], learner: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            store.versions.paths.extend(path)
            store.versions.ends.push(store.versions.paths.count.i64())
            store.versions.spans.push(-1)
            store.versions.spans.push(-1)
            store.versions.learners.push(learner)
            store.versions.ends.count.i64() - 1

        # The version of a learner that came free last, or -1.
        def freed_last(store: ReplayStore&, learner: i64) -> i64 can[Abort.Panic]:
            for back in 1..=store.versions.free.count:
                place: i64 = store.versions.free.count.i64() - back.i64()
                return place if store.versions.learners[store.versions.free[place]] == learner
            -1

        def path_of(store: ReplayStore&, learner: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            store.learners.paths[(store.learners.ends[learner - 1].usize() if learner > 0 else 0):store.learners.ends[learner].usize()].clone()

        def learner_entered(store: mutable ReplayStore&, path: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            store.learners.paths.extend(path)
            store.learners.ends.push(store.learners.paths.count.i64())
            store.learners.last.push(0)
            store.learners.last.count.i64() - 1

    public:
        # The number of a library, registered once. Versions and judges are named by it.
        def library(store: mutable ReplayStore&, path: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            found: i64 = named(store, path)
            found if found >= 0 else entered(store, path, -1)

        # The number of a learner, registered once.
        def learner(store: mutable ReplayStore&, path: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            found: i64 = StoreParts::listed(store.learners.paths[:], store.learners.ends[:], path)
            found if found >= 0 else learner_entered(store, path)

        # A version of a learner that is not in use: one that was given up, or a new one.
        def taken(store: mutable ReplayStore&, learner: i64) -> i64 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            place: i64 = freed_last(store, learner)
            if place >= 0:
                version: i64 = store.versions.free[place]
                for later in place.usize() + 1..<store.versions.free.count |store|:
                    store.versions.free[later - 1] <- store.versions.free[later]
                _ = store.versions.free.pop()
                version
            else:
                fresh(store, learner)

        def given_up(store: mutable ReplayStore&, version: i64) -> void can[Memory.Allocate, Abort.Panic]:
            store.versions.free.push(version)

        # Give up a fitted version that no route names. Its parameters' bytes may be used again.
        def retired(store: mutable ReplayStore&, version: i64) -> void can[Memory.Allocate, Abort.Panic]:
            if store.versions.learners[version] >= 0 and store.versions.spans[2 * version] >= 0:
                store.versions.unused <- store.versions.unused + store.versions.spans[2 * version + 1] - store.versions.spans[2 * version]
                store.versions.spans[2 * version] <- -1
                store.versions.spans[2 * version + 1] <- -1
                given_up(store, version)

        # Room for NEEDED more bytes of parameters: by moving those in use together if that makes it, else by growing.
        def room_for(store: mutable ReplayStore&, needed: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            return if free_room(store) >= needed
            if free_room(store) + store.versions.unused >= needed:
                store.versions.used <- try Native::compact_parameters(store.versions.spans[:], store.versions.room[:])
                store.versions.unused <- 0
            if free_room(store) < needed:
                more: i64 = needed - free_room(store) if needed - free_room(store) > store.versions.room.count.i64() else store.versions.room.count.i64()
                store.versions.room.resize(store.versions.room.count + more.usize())

        def free_room(store: ReplayStore&) -> i64:
            store.versions.room.count.i64() - store.versions.used

        # Register a version that a learner fitted elsewhere.
        def fitted(store: mutable ReplayStore&, learner: i64, parameters: view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            requires learner >= 0 and learner.usize() < store.learners.last.count and parameters.len > 0
            try room_for(store, parameters.len.i64())
            version: i64 = taken(store, learner)
            for byte in parameters |store|:
                store.versions.room[store.versions.used] <- byte
                store.versions.used <- store.versions.used + 1
            store.versions.spans[2 * version] <- store.versions.used - parameters.len.i64()
            store.versions.spans[2 * version + 1] <- store.versions.used
            version

    private:
        # The library of a path: versions that learners fit have a learner's path and are not meant.
        def named(store: ReplayStore&, path: view[u8]) -> i64 can[Abort.Panic]:
            for version, stop in store.versions.ends.enumerate():
                continue if store.versions.learners[version] >= 0
                known: view[u8] = store.versions.paths[(store.versions.ends[version - 1].usize() if version > 0 else 0):stop.usize()]
                return version.i64() if known.len == path.len and (all index in 0..<path.len where known[index] == path[index])
            -1

        def fresh(store: mutable ReplayStore&, learner: i64) -> i64 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                path: darray[u8] = path_of(store, learner)
                _ = entered(store, path[:], learner)
            store.versions.ends.count.i64() - 1

module ReplayStores:
    public:
        def terms_fit(terms: StoreTerms) -> bool:
            terms.capacity > 0 and terms.most >= 0 and terms.confidence >= 0.0 and terms.confidence <= 1.0

        def empty(terms: StoreTerms) -> ReplayStore can[Memory.Allocate, Abort.Panic]:
            requires terms_fit(terms)
            ReplayStore{terms: terms, cases: StoredCases{owners: [], inputs: [], input_ends: [], labels: [], label_ends: [], baseline: [], known: [], outcomes: []}, versions: StoredVersions{paths: [], ends: [], spans: [], learners: [], room: [], used: 0, unused: 0, free: []}, learners: StoredLearners{paths: [], ends: [], last: []}, routes: StoredRoutes{places: [], tallies: []}, work: StoreWork{row: [], verdict: [0, 0, 0], answers: [], ends: [], told: []}}

        # Add a route served by a version, and judged by another or by equal bytes where JUDGE is -1.
        def routed(store: mutable ReplayStore&, version: i64, judge: i64) -> i64 error[StoreError] can[Memory.Allocate, Abort.Panic]:
            raise StoreError.Unknown if not StoreParts::is_version(store, version) or (judge != -1 and not StoreParts::is_version(store, judge))
            store.routes.places.push(version)
            store.routes.places.push(judge)
            for _ in 0..<4 |store|:
                store.routes.tallies.push(0)
            store.routes.places.count.i64() / 2 - 1

        def retained(store: mutable ReplayStore&, route: i64, input: view[u8], label: view[u8], right: bool) -> i64 error[StoreError] can[Memory.Allocate, Abort.Panic]:
            raise StoreError.Unknown if not StoreParts::is_route(store, route)
            raise StoreError.Shape if input.len == 0 or label.len == 0
            raise StoreError.Full if store.cases.owners.count.i64() >= store.terms.most
            added(store, route, input, label, right)
            store.cases.owners.count.i64() - 1

        # Retain cases of one route, all or none, from packed columns. Their ends may count on from columns packed before.
        def columns_retained(store: mutable ReplayStore&, route: i64, inputs: view[u8], input_ends: view[i64], labels: view[u8], label_ends: view[i64], right: view[u8]) -> void error[StoreError] can[Memory.Allocate, Abort.Panic]:
            raise StoreError.Shape if label_ends.len != input_ends.len or right.len != input_ends.len
            return if input_ends.len == 0
            raise StoreError.Shape if not whole(input_ends, inputs.len) or not whole(label_ends, labels.len)
            try room_for_cases(store, route, input_ends.len)
            joined(&store.cases.inputs, &store.cases.input_ends, inputs, input_ends)
            joined(&store.cases.labels, &store.cases.label_ends, labels, label_ends)
            for bit in right |store|:
                noted(store, route, bit != 0)

        # Replay encoded proposals: one row for each, every route's candidate or -1.
        def replayed(store: mutable ReplayStore&, candidates: view[i64], max_losses: i64, install: bool, tallies: mutable view[i64], verdicts: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            (try Native::replay(StoreParts::versions_of(store), store.routes.places[:], candidates, store.cases.owners[:], StoreParts::cases_of(store), StoreParts::replaying(store, max_losses, install), store.cases.known[:], store.cases.outcomes[:], tallies, verdicts) can Global{Read,Write}).cases

        # Replay one proposal that gives ROUTES these VERSIONS. The verdict is the work's.
        def gated(store: mutable ReplayStore&, max_losses: i64, install: bool) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            _ = try Native::replay(StoreParts::versions_of(store), store.routes.places[:], store.work.row[:], store.cases.owners[:], StoreParts::cases_of(store), StoreParts::replaying(store, max_losses, install), store.cases.known[:], store.cases.outcomes[:], store.routes.tallies[:], store.work.verdict[:]) can Global{Read,Write}

        # Write a proposal into the work's row.
        def proposed(store: mutable ReplayStore&, routes: view[i64], versions: view[i64]) -> void error[StoreError] can[Memory.Allocate, Abort.Panic]:
            raise StoreError.Shape if versions.len != routes.len
            raise StoreError.Unknown if (any route in routes where not StoreParts::is_route(store, route)) or (any version in versions where not StoreParts::is_version(store, version))
            store.work.row.clear()
            for _ in 0..<store.routes.places.count / 2 |store|:
                store.work.row.push(-1)
            for place, route in routes.enumerate() |store|:
                store.work.row[route] <- versions[place]

        # Record what the current versions answer on chosen cases, and give how many had an answer.
        def recorded(store: ReplayStore&, cases: view[i64], route: i64, answers: mutable view[u8], ends: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            (try Native::record_answers(StoreParts::versions_of(store), store.routes.places[:], store.cases.owners[:], StoreParts::cases_of(store), cases, route, store.terms.capacity, store.terms.confidence, answers, ends) can Global{Read,Write}).answered

        # Give a route another version and forget what was known of the old one's answers. Gives the old one.
        def installed(store: mutable ReplayStore&, route: i64, version: i64) -> i64 error[StoreError] can[Memory.Allocate, Abort.Panic]:
            raise StoreError.Unknown if not StoreParts::is_route(store, route) or not StoreParts::is_version(store, version)
            replaced: i64 = store.routes.places[2 * route]
            store.routes.places[2 * route] <- version
            store.cases.known[0:store.cases.owners.len] <-
                [0 if owner == route else store.cases.known[place] for place, owner in store.cases.owners.enumerate()]
            StoreVersions::retired(store, replaced) if not StoreParts::is_serving(store, replaced)
            replaced

    private:
        def noted(store: mutable ReplayStore&, route: i64, right: bool) -> void can[Memory.Allocate, Abort.Panic]:
            store.cases.owners.push(route)
            store.cases.baseline.push(1 if right else 0)
            store.cases.known.push(0)
            store.cases.outcomes.push(0)

        def added(store: mutable ReplayStore&, route: i64, input: view[u8], label: view[u8], right: bool) -> void can[Memory.Allocate, Abort.Panic]:
            store.cases.inputs.extend(input)
            store.cases.input_ends.push(store.cases.inputs.count.i64())
            store.cases.labels.extend(label)
            store.cases.label_ends.push(store.cases.labels.count.i64())
            noted(store, route, right)

        def room_for_cases(store: ReplayStore&, route: i64, count: usize) -> void error[StoreError]:
            raise StoreError.Unknown if not StoreParts::is_route(store, route)
            raise StoreError.Full if count.i64() > store.terms.most - store.cases.owners.count.i64()

        # Whether every piece is something and the last one ends the bytes.
        def whole(ends: view[i64], length: usize) -> bool can[Abort.Panic]:
            first: i64 = ends[ends.len - 1] - length.i64()
            all place in 0..<ends.len where ends[place] > (ends[place - 1] if place > 0 else first)

        def joined(bytes: mutable darray[u8]&, ends: mutable darray[i64]&, more: view[u8], more_ends: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            shift: i64 = bytes.count.i64() + more.len.i64() - more_ends[more_ends.len - 1]
            bytes.extend(more)
            for stop in more_ends |ends|:
                ends.push(stop + shift)

# How a consolidation ended: the candidate, or -1 where there was none; whether it was taken into use; the cases it
# was replayed on and the calls that took; and the version no route names any more, or -1.
module StoreConsolidation:
    private:
        # A fitting library names the room it needs once, and again only if it breaks its word.
        const FittingAttempts: usize = 3
        const NeedsRoom: i64 = 2
        const Declined: i64 = 1

        def room_for_answers(store: mutable ReplayStore&, cases: usize) -> void can[Memory.Allocate, Abort.Panic]:
            store.work.answers.resize(store.terms.capacity.usize() * cases)
            store.work.ends.resize(cases)

        # Tell what came of it, and give up the version that was replaced if no route names it.
        def ended(store: mutable ReplayStore&, candidate: i64, replaced: i64) -> void can[Memory.Allocate, Abort.Panic]:
            accepted: bool = candidate >= 0 and store.work.verdict[0] == 1
            retired: i64 = replaced if accepted and not StoreParts::is_serving(store, replaced) else -1
            StoreVersions::retired(store, retired) if retired >= 0
            store.work.told.clear()
            store.work.told.extend([candidate, 1 if accepted else 0, store.work.verdict[1], store.work.verdict[2], retired][:])

        # One attempt of a learner in the room there is. Gives what became of it.
        def attempted(store: mutable ReplayStore&, route: i64, version: i64, cases: view[i64], max_losses: i64) -> Fitted error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            fitting: Fitting = Fitting{slot: version, room_first: store.versions.used, room_stop: store.versions.room.count.i64()}
            try Native::consolidate_fitted(store.versions.paths[:], store.versions.ends[:], store.versions.spans[:], store.versions.room[:], store.routes.places[:], store.cases.owners[:], StoreParts::cases_of(store), StoreParts::replaying(store, max_losses, true), store.cases.known[:], store.cases.outcomes[:], store.routes.tallies[:], store.work.verdict[:], route, fitting, cases, store.work.answers[:], store.work.ends[:]) can Global{Read,Write}

        # Fit VERSION, in as much room as its learner asks for.
        def fit(store: mutable ReplayStore&, route: i64, learner: i64, version: i64, cases: view[i64], max_losses: i64) -> Fitted error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try StoreVersions::room_for(store, store.learners.last[learner])
            for _ in 0..<FittingAttempts |store|:
                fitted: Fitted = try attempted(store, route, version, cases, max_losses) can Global{Read,Write}
                return fitted if fitted.status != NeedsRoom
                try StoreVersions::room_for(store, fitted.bytes)
            raise EpisodeError.InvalidResponse

        def settled_fit(store: mutable ReplayStore&, learner: i64, version: i64, fitted: Fitted) -> void can[Memory.Allocate, Abort.Panic]:
            accepted: bool = fitted.status != Declined and store.work.verdict[0] == 1
            store.learners.last[learner] <- fitted.bytes if fitted.status != Declined else store.learners.last[learner]
            store.versions.used <- store.versions.used + fitted.bytes if accepted else store.versions.used
            StoreVersions::given_up(store, version) if not accepted

    public:
        # The first of OPTIONS that answers CASES as the current version does replaces it if the gate admits that.
        def selected(store: mutable ReplayStore&, route: i64, options: view[i64], cases: view[i64], max_losses: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if not StoreParts::is_route(store, route)
            replaced: i64 = store.routes.places[2 * route]
            room_for_answers(store, cases.len)
            candidate: i64 = try Native::consolidate_selected(StoreParts::versions_of(store), store.routes.places[:], store.cases.owners[:], StoreParts::cases_of(store), StoreParts::replaying(store, max_losses, true), store.cases.known[:], store.cases.outcomes[:], store.routes.tallies[:], store.work.verdict[:], route, options, cases, store.work.answers[:], store.work.ends[:]) can Global{Read,Write}
            ended(store, candidate, replaced)

        # What LEARNER fits to the current version's answers on CASES replaces it if the gate admits that.
        def fitted(store: mutable ReplayStore&, route: i64, learner: i64, cases: view[i64], max_losses: i64) -> void error[EpisodeError] can[Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires StoreParts::is_route(store, route) and learner >= 0 and learner.usize() < store.learners.last.count
            replaced: i64 = store.routes.places[2 * route]
            room_for_answers(store, cases.len)
            version: i64 = StoreVersions::taken(store, learner)
            catch fit(store, route, learner, version, cases, max_losses) can Global{Read,Write}:
                outcome:
                    settled_fit(store, learner, version, outcome)
                    ended(store, -1 if outcome.status == Declined else version, replaced)
                error reason:
                    StoreVersions::given_up(store, version)
                    raise reason

        # Gate one route's VERSION and take it into use if admitted.
        def tried(store: mutable ReplayStore&, route: i64, version: i64, max_losses: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            replaced: i64 = store.routes.places[2 * route]
            try ReplayStores::gated(store, max_losses, true) can Global{Read,Write}
            ended(store, version, replaced)
