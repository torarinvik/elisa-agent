"""
The C interface of searches for routes over expert libraries by the contracts that these declare (THEORY §20.22), by size or
by what their witnesses suggest.

`compositions_open` keeps the experts whose contracts are the lines of `contracts`, such as `(?a -> ?b) seq[?a] -> seq[?b]`,
each with its cost, a byte that tells whether it has a witness, and its library: `paths` has their paths, each zero-ended and
ending at its entry of `path_ends`. `universe` has the types that a variable may stand for, one on each line, and `request`
is the contract of the routes. With `ruled` the space can be searched by witnesses. `blamed` receives the expert that a
refusal is about, or -1.

A search takes many targets. Each example is its inputs and then its answer, a value ending at each of `ends`, and target t
has the examples up to number `target_ends[t]`. Its route, an expression in the numbering of `elisa_agent_programs_learn`,
ends at `route_ends[t]` and is empty where none was found. Where `routes` is too short for all, status 87 says so, and the
last of `route_ends` how long it must be. `enumerate` gives each target the first route by size within `largest` and `work`,
and in `counters` its work, candidates, evaluations, kept routes and whether its work ran out. `deepen` searches by witnesses
in rounds that go deeper and spend more, up to the limits of its rule, and gives the work and the expansions of each target.
`suggest` makes one such search, to the rule's depth. `oracle` is the zero-ended path of the library that answers what
witnesses ask, or empty.

Status 20 says that lengths or numbers do not belong together or a contract cannot be read, 231 that the request names a type
outside the universe, 232 that an expert without inputs is for one outside it, and 233 that there are more ground rules than a
search may have.
"""
include "../../searches/compositions.elisa.inc"
include "../../learning/witness_rounds.elisa.inc"
include "../handles.elisa.inc"

struct ElisaAgentCompositionRule layout(c):
    depth: i64
    expansions: i64
    # The most work of one target, which `suggest` does not read.
    work: i64
    # The most bytes of one value.
    value_bytes: i64
    # The largest size of an enumerated route where no rule makes a goal, or 0 for no such routes, and the work on one.
    fallback_size: i64
    fallback_work: i64
    # How many questions witnesses may ask.
    questions: i64
    # Whether every rule is also tried with the hints of its inputs.
    hinted: u32

handler static RoutesLent(routes: mutable view[i64]) for Native::WitnessOutput:
    def write(start: usize, route: view[i64]) -> void:
        return if route.len > routes.len or start > routes.len - route.len
        for place, entry in route.enumerate() |routes|:
            routes[start + place] <- entry

module CompositionInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87

        def refused(reason: CompositionError) -> i32:
            match reason:
                CompositionError.Malformed: Shape
                CompositionError.Unlisted: 231
                CompositionError.Unbound: 232
                CompositionError.Crowded: 233

        def status(reason: EpisodeError) -> i32:
            match reason:
                EpisodeError.InvalidContract: Shape
                EpisodeError.InvalidObservation: Shape
                EpisodeError.Unavailable: 84
                EpisodeError.ReleaseFailed: 84
                EpisodeError.ResourceLimit: 23
                _: 85

        def aids_of(rule: ElisaAgentCompositionRule&, oracle: view[u8]) -> CompositionAids:
            CompositionAids{value_room: rule.value_bytes, hinted: rule.hinted != 0, fallback: CompositionFallback{size: rule.fallback_size, work: rule.fallback_work}, oracle: oracle, questions: rule.questions}

        def fitting(written: usize, room: usize) -> i32:
            Success if written <= room else Small

        def enumerated(space: CompositionSpace&, values: view[u8], ends: view[i64], target_ends: view[i64], largest: i64, work: i64, value_bytes: i64, routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            can Native::WitnessOutput with RoutesLent(routes):
                catch Compositions::enumerated(space, CompositionExamples{values: values, ends: ends, target_ends: target_ends}, largest, work, value_bytes, route_ends, counters) can Global{Read,Write}:
                    written: fitting(written, routes.len)
                    error reason: status(reason)

        def suggested(space: CompositionSpace&, values: view[u8], ends: view[i64], target_ends: view[i64], rule: ElisaAgentCompositionRule&, oracle: view[u8], routes: mutable view[i64], route_ends: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            can Native::WitnessOutput with RoutesLent(routes):
                catch Compositions::searched(space, CompositionExamples{values: values, ends: ends, target_ends: target_ends}, aids_of(rule, oracle), rule.depth, rule.expansions, route_ends) can Global{Read,Write}:
                    written: fitting(written, routes.len)
                    error reason: status(reason)

        def deepened_routes(space: CompositionSpace&, values: view[u8], ends: view[i64], target_ends: view[i64], rule: ElisaAgentCompositionRule&, oracle: view[u8], routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            can Native::WitnessOutput with RoutesLent(routes):
                catch Compositions::fitted(space, CompositionExamples{values: values, ends: ends, target_ends: target_ends}, aids_of(rule, oracle), CompositionLimits{depth: rule.depth, expansions: rule.expansions, work: rule.work}, route_ends, counters) can Global{Read,Write}:
                    written: fitting(written, routes.len)
                    error reason: status(reason)

    public:
        def open(contracts: view[u8], costs: view[i64], witnessed: view[u8], universe: view[u8], request: view[u8], ruled: u32, paths: view[u8], path_ends: view[i64], blamed: mutable view[i64], compositions: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if blamed.len != 1 or compositions.len != 1
            catch Compositions::opened(contracts, costs, witnessed, universe, request, ruled != 0, paths, path_ends, blamed):
                space: Handles::settled[CompositionSpace](space, compositions)
                error reason: refused(reason)

        def close(compositions: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[CompositionSpace](compositions)

        def enumerate(compositions: uintptr, values: view[u8], ends: view[i64], target_ends: view[i64], largest: i64, work: i64, value_bytes: i64, routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            return Shape if compositions == 0
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = enumerated(Handles::at[CompositionSpace](compositions), values, ends, target_ends, largest, work, value_bytes, routes, route_ends, counters) can Global{Read,Write}
            LibraryTurns::ended() can Global{Read,Write}
            answer

        def suggest(compositions: uintptr, values: view[u8], ends: view[i64], target_ends: view[i64], rule: ElisaAgentCompositionRule&, oracle: view[u8], routes: mutable view[i64], route_ends: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            return Shape if compositions == 0
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = suggested(Handles::at[CompositionSpace](compositions), values, ends, target_ends, rule, oracle, routes, route_ends) can Global{Read,Write}
            LibraryTurns::ended() can Global{Read,Write}
            answer

        def deepen(compositions: uintptr, values: view[u8], ends: view[i64], target_ends: view[i64], rule: ElisaAgentCompositionRule&, oracle: view[u8], routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]:
            return Shape if compositions == 0
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = deepened_routes(Handles::at[CompositionSpace](compositions), values, ends, target_ends, rule, oracle, routes, route_ends, counters) can Global{Read,Write}
            LibraryTurns::ended() can Global{Read,Write}
            answer

export type ElisaAgentCompositionRule
export fn elisa_agent_compositions_open(contracts: view[u8], costs: view[i64], witnessed: view[u8], universe: view[u8], request: view[u8], ruled: u32, paths: view[u8], path_ends: view[i64], blamed: mutable view[i64], compositions: mutable view[uintptr]) -> i32 = CompositionInterface::open
export fn elisa_agent_compositions_close(compositions: uintptr) -> void = CompositionInterface::close
export fn elisa_agent_compositions_enumerate(compositions: uintptr, values: view[u8], ends: view[i64], target_ends: view[i64], largest: i64, work: i64, value_bytes: i64, routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i32 = CompositionInterface::enumerate
export fn elisa_agent_compositions_suggest(compositions: uintptr, values: view[u8], ends: view[i64], target_ends: view[i64], rule: ElisaAgentCompositionRule&, oracle: view[u8], routes: mutable view[i64], route_ends: mutable view[i64]) -> i32 = CompositionInterface::suggest
export fn elisa_agent_compositions_deepen(compositions: uintptr, values: view[u8], ends: view[i64], target_ends: view[i64], rule: ElisaAgentCompositionRule&, oracle: view[u8], routes: mutable view[i64], route_ends: mutable view[i64], counters: mutable view[i64]) -> i32 = CompositionInterface::deepen
