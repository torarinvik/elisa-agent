# The Python functions of the searches over native experts. Each answers with the routes' words one after another, as the
# host's 64-bit integers, after making room for `room` of them.
include "./compositions.elisa.inc"

handler static WordsAsBytes(output: mutable darray[u8]&) for Native::WitnessOutput:
    def write(start: usize, route: view[i64]) -> void:
        return if route.len == 0
        words: view[u8] =
            first: u8& = (&route[0]).cast[u8&] can Unsafe.PointerCast
            DynArrayView{data: first, len: route.len * size_of(i64)}
        output.extend(words)

def enumerate_routes(space: CompositionSpace&, values: view[u8], value_ends: view[i64], target_ends: view[i64], largest: i64, work: i64, value_room: i64, room: i64, route_ends: mutable view[i64], counters: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    output: mutable darray[u8] = try reserved(room)
    _ = |output, route_ends, counters|
        can Native::WitnessOutput with WordsAsBytes(&output):
            _ = try Compositions::enumerated(space, CompositionExamples{values: values, ends: value_ends, target_ends: target_ends}, largest, work, value_room, route_ends, counters) can Global{Read,Write}
    output

def search_witnesses(space: CompositionSpace&, values: view[u8], value_ends: view[i64], target_ends: view[i64], fallback_size: i64, fallback_work: i64, value_room: i64, hinted: bool, depth: i64, expansions: i64, oracle: view[u8], questions: i64, room: i64, route_ends: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    output: mutable darray[u8] = try reserved(room)
    _ = |output, route_ends|
        can Native::WitnessOutput with WordsAsBytes(&output):
            aids = CompositionAids{value_room: value_room, hinted: hinted, fallback: CompositionFallback{size: fallback_size, work: fallback_work}, oracle: oracle, questions: questions}
            _ = try Compositions::searched(space, CompositionExamples{values: values, ends: value_ends, target_ends: target_ends}, aids, depth, expansions, route_ends) can Global{Read,Write}
    output

def fit_witnesses(space: CompositionSpace&, values: view[u8], value_ends: view[i64], target_ends: view[i64], fallback_size: i64, fallback_work: i64, value_room: i64, hinted: bool, depth: i64, expansions: i64, work: i64, oracle: view[u8], questions: i64, room: i64, route_ends: mutable view[i64], counters: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    output: mutable darray[u8] = try reserved(room)
    _ = |output, route_ends, counters|
        can Native::WitnessOutput with WordsAsBytes(&output):
            aids = CompositionAids{value_room: value_room, hinted: hinted, fallback: CompositionFallback{size: fallback_size, work: fallback_work}, oracle: oracle, questions: questions}
            _ = try Compositions::fitted(space, CompositionExamples{values: values, ends: value_ends, target_ends: target_ends}, aids, CompositionLimits{depth: depth, expansions: expansions, work: work}, route_ends, counters) can Global{Read,Write}
    output

def reserved(room: i64) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
    raise EpisodeError.ResourceLimit if room < 0 or room.usize() > Native::MaxWitnessWords
    output: mutable darray[u8] = []
    output <- output.reserve(room.usize() * size_of(i64))
    output
