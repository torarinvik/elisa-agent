"""
A learner that keeps what it was shown (THEORY §43): the cases, the routes that
answer them, the versions of each route and what each version is known to get
right, all in memory of its own.

A route is served by one version: an expert library, or parameters a fitting
library produced. A case belongs to a route. One whose outcome under a trusted
earlier version is known is evidence: the gate replays it before a route
changes, and ordinary eviction keeps it. Any other case is experience: it is
screened and learned from, and goes first when memory is short.
"""
include "../experts.elisa.inc"
include "../learning/bounds.elisa.inc"
include "./replay.elisa.inc"
include "./recording.elisa.inc"
include "./fitting.elisa.inc"
include "./sampling.elisa.inc"
include "./testing.elisa.inc"
include "../learning/version_space.elisa.inc"

error LearnerError:
    # The arguments do not belong together.
    Shape
    # A chance, a limit or a level is out of range.
    Setting
    # No version, route or case has this number.
    Unknown
    # The cases' bytes would pass what the learner may keep.
    Full
    # A route that would change has no evidence, or lost some to a forced eviction.
    Evidence
    # Too few cases for what was asked.
    Few
    # A library could not be opened, or lacks a function it needs.
    Unavailable
    # A library broke its contract.
    Response
    # The saved learner is not whole.
    Damaged

struct LearnerSettings:
    # The most bytes of one answer, and of all cases' inputs and labels.
    answer_bytes: i64
    case_bytes: i64
    # The least chance an answer needs to stand.
    confidence: f64
    # The chance that any screening ever wrongly finds that no rule can answer a route.
    screening: f64

# Cases in the order they came, their inputs and labels packed.
struct CasePool:
    numbers: mutable darray[i64]
    owners: mutable darray[i64]
    inputs: mutable darray[u8]
    input_ends: mutable darray[i64]
    labels: mutable darray[u8]
    label_ends: mutable darray[i64]
    # Whether the trusted earlier version was right on each. Experience has zeros.
    baseline: mutable darray[u8]

struct VersionTable:
    paths: mutable darray[u8]
    ends: mutable darray[i64]
    # Two for each version: where its parameters lie, or -1.
    spans: mutable darray[i64]
    parameters: mutable darray[u8]
    # An expert library, a fitting library, or the number of the fitting library a version came from.
    kinds: mutable darray[i64]

struct RouteTable:
    # Two for each route: its version, and its judge or -1.
    places: mutable darray[i64]
    # Evidence lost to forced evictions and not yet replaced.
    lost: mutable darray[i64]
    # Experience numbered below this has been screened.
    screened: mutable darray[i64]
    tallies: mutable darray[i64]

struct LearnerProgress:
    # The number of the next case, and the screenings done.
    cases: mutable i64
    screenings: mutable i64

struct RetainedLearner:
    memory: owned region
    settings: LearnerSettings
    progress: mutable LearnerProgress
    evidence: mutable CasePool @memory
    # What is known of the current versions on the evidence, and how the last candidates did.
    known: mutable darray[u8] @memory
    outcomes: mutable darray[u8] @memory
    experience: mutable CasePool @memory
    versions: mutable VersionTable @memory
    routes: mutable RouteTable @memory

module LearnerParts:
    public:
        const ExpertLibrary: i64 = -1
        const FittingLibrary: i64 = -2

        def failed(reason: EpisodeError) -> LearnerError:
            match reason:
                EpisodeError.Unavailable: LearnerError.Unavailable
                EpisodeError.ReleaseFailed: LearnerError.Unavailable
                EpisodeError.InvalidResponse: LearnerError.Response
                _: LearnerError.Shape

        def chance(value: f64) -> bool:
            value >= 0.0 and value <= 1.0

        def valid(settings: LearnerSettings) -> bool:
            settings.answer_bytes > 0 and settings.case_bytes >= 0 and chance(settings.confidence) and settings.screening > 0.0 and settings.screening < 1.0

        def held(pool: CasePool&) -> i64:
            (pool.inputs.count + pool.labels.count).i64()

        def input_of[@pool](pool: CasePool& @pool, index: usize) -> view[u8] @pool can[Abort.Panic]:
            pool.inputs[(pool.input_ends[index - 1].usize() if index > 0 else 0):pool.input_ends[index].usize()]

        def label_of[@pool](pool: CasePool& @pool, index: usize) -> view[u8] @pool can[Abort.Panic]:
            pool.labels[(pool.label_ends[index - 1].usize() if index > 0 else 0):pool.label_ends[index].usize()]

        # Where the case with this number is. Numbers grow along a pool.
        def place_of(pool: CasePool&, number: i64) -> usize? can[Abort.Panic]:
            first =
                while first < last |first: mutable usize = 0, last: mutable usize = pool.numbers.count| -> first:
                    middle = first + (last - first) / 2
                    first, last <- (middle + 1, last) if pool.numbers[middle] < number else (first, middle)
            first if first < pool.numbers.count and pool.numbers[first] == number else null

        def is_version(versions: VersionTable&, version: i64) -> bool can[Abort.Panic]:
            return false if version < 0 or version.usize() >= versions.kinds.count
            versions.kinds[version] == ExpertLibrary or (versions.kinds[version] >= 0 and versions.spans[2 * version] >= 0)

        def is_route(routes: RouteTable&, route: i64) -> bool:
            route >= 0 and route.usize() < routes.lost.count

        def is_serving(routes: RouteTable&, version: i64) -> bool:
            any place in routes.places where place == version

        def lent[@table](versions: VersionTable& @table) -> Versions @table:
            Versions{paths: versions.paths[:], ends: versions.ends[:], parameters: versions.parameters[:], spans: versions.spans[:]}

        def cases_of[@pool](pool: CasePool& @pool) -> RetainedCases @pool:
            RetainedCases{inputs: pool.inputs[:], input_ends: pool.input_ends[:], labels: pool.labels[:], label_ends: pool.label_ends[:], baseline: pool.baseline[:]}
