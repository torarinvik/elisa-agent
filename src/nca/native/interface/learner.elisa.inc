"""
The C interface of a learner that keeps its cases, versions and routes.

`learner_open` gives a handle to a learner the library holds until `learner_close`,
the one kind of memory it keeps. A learner's file is what `learner_save` writes and
`learner_resume` reads: bytes to put in a file or in a store's entry.

`learner_library` adds an expert library, or with `fits` one that fits versions.
`learner_route` adds a route served by a version and judged by a library, or by equal
bytes where `judge` is -1. `learner_record` keeps a case: `standing` is 1 or 0 where a
trusted earlier version was right or wrong on it, which makes it evidence, and -1 for
experience. `learner_screen` asks whether a route's next `count` cases of experience,
seen by no earlier screening, refute every fixed rule that errs with at most chance
`tolerance`: `counts` receives the answer, the contradictions found and those needed or
-1. They must be independent draws from use.

`learner_gate` replays the evidence of the routes named and accepts their new versions
if each loses at most `max_losses` of the cases the trusted version got right, and of
those its current one does: `counts` receives the answer, the cases and the library
calls. With `install` an accepted version serves from then on. `learner_consolidate`
has a fitting library learn what a route answers now, on the named cases or all its
experience, and gates the result: `counts` receives 1 if it was installed, 0 if refused
or -1 if the library declined, then the new version or -1, the examples, the cases
replayed and the calls.

`learner_evict` removes the named cases in turn, or with none named the oldest
experience, until `needed` bytes are free, or all where it is negative. Evidence goes
only if `forced`. `counts` receives the cases removed, the bytes freed and the named
cases kept, and `lost` the evidence each route lost. A route may not change until as
much new evidence is recorded.

Expert libraries open in a table all learners share, so of the calls that ask a library
(`gate`, `consolidate`, `answer`) and `keep_libraries` only one may run at a time. Other
calls on different learners may run at the same time; a learner takes one call at a
time. A library stays open between calls only within `keep_libraries`' limit, at first 0.
"""
include "../retention/learner_cases.elisa.inc"
include "../retention/learner_routes.elisa.inc"
include "../retention/learner_image.elisa.inc"

extern calloc(count: usize, size: usize) -> uintptr

module LearnerInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Setting: i32 = 23
        const Small: i32 = 87

        def status(reason: LearnerError) -> i32:
            match reason:
                LearnerError.Shape: Shape
                LearnerError.Setting: Setting
                LearnerError.Unknown: 80
                LearnerError.Full: 81
                LearnerError.Evidence: 82
                LearnerError.Few: 83
                LearnerError.Unavailable: 84
                LearnerError.Response: 85
                LearnerError.Damaged: 86

        def at(handle: uintptr) -> mutable RetainedLearner& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable RetainedLearner&] can Unsafe.PointerCast

        # Move a learner to an address of its own.
        def settled(learner: RetainedLearner, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(RetainedLearner))
                assert address != 0
                _ =
                    place: mutable RetainedLearner& = at(address)
                    place[0] <- move learner
                address
            Success

        def dropped(learner: RetainedLearner) -> void can[Memory.Release]:
            destroy learner

        def given(output: mutable view[i64], values: view[i64]) -> i32 can[Abort.Panic]:
            requires output.len == values.len
            for index in 0..<values.len |output|:
                output[index] <- values[index]
            Success

        def noted(output: mutable view[i64], value: i64) -> i32 can[Abort.Panic]:
            output[0] <- value
            Success

        # The library's own copy of a path, with its zero byte.
        def spelled(path: cstr) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            spelling: mutable darray[u8] = darray[u8](path[:])
            spelling <- spelling.push(0)
            spelling

        def standing_of(standing: i32) -> CaseStanding?:
            match standing:
                -1: CaseStanding.Experience
                0: CaseStanding.Failed
                1: CaseStanding.Passed
                _: null

    public:
        def keep(limit: i64, resident: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if resident.len != 1
            catch keep_libraries(limit) can Global{Read,Write}:
                open: noted(resident, open)
                error reason: status(LearnerParts::failed(reason))

        def open(answer_bytes: i64, case_bytes: i64, confidence: f64, screening: f64, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch LearnerImage::opened(LearnerSettings{answer_bytes: answer_bytes, case_bytes: case_bytes, confidence: confidence, screening: screening}):
                learner: settled(move learner, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable RetainedLearner& = at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def library(handle: uintptr, path: cstr, fits: u32, number: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or number.len != 1
            spelling: darray[u8] = spelled(path)
            catch LearnerRoutes::registered(at(handle), spelling[:], fits != 0):
                version: noted(number, version)
                error reason: status(reason)

        def route(handle: uintptr, version: i64, judge: i64, number: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or number.len != 1
            catch LearnerRoutes::routed(at(handle), version, judge):
                added: noted(number, added)
                error reason: status(reason)

        def record(handle: uintptr, route: i64, input: view[u8], label: view[u8], standing: i32, number: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or number.len != 1
            stood: CaseStanding = get standing_of(standing) else return Setting
            catch LearnerCases::recorded(at(handle), route, input, label, stood):
                added: noted(number, added)
                error reason: status(reason)

        def screen(handle: uintptr, route: i64, count: i64, tolerance: f64, counts: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or counts.len != 3
            catch LearnerCases::screened(at(handle), route, count, tolerance):
                found:
                    values: i64[3] = [1 if found.refuted else 0, found.pairs, found.threshold]
                    given(counts, values[:])
                error reason: status(reason)

        def gate(handle: uintptr, routes: view[i64], versions: view[i64], max_losses: i64, install: u32, counts: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or counts.len != 3
            catch LearnerRoutes::gated(at(handle), routes, versions, max_losses, install != 0) can Global{Read,Write}:
                verdict:
                    values: i64[3] = [1 if verdict.accepted else 0, verdict.cases, verdict.calls]
                    given(counts, values[:])
                error reason: status(reason)

        def consolidate(handle: uintptr, route: i64, fitter: i64, cases: view[i64], max_losses: i64, counts: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or counts.len != 5
            catch LearnerRoutes::consolidated(at(handle), route, fitter, cases, max_losses) can Global{Read,Write}:
                done:
                    values: i64[5] = [LearnerRoutes::ending_of(done.ending), done.version, done.examples, done.verdict.cases, done.verdict.calls]
                    given(counts, values[:])
                error reason: status(reason)

        def evict(handle: uintptr, cases: view[i64], needed: i64, forced: u32, counts: mutable view[i64], lost: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or counts.len != 3
            catch LearnerCases::evicted(at(handle), cases, needed, forced != 0, lost):
                gone:
                    values: i64[3] = [gone.removed, gone.freed, gone.kept]
                    given(counts, values[:])
                error reason: status(reason)

        def answer(handle: uintptr, route: i64, input: view[u8], output: mutable view[u8], size: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or size.len != 1
            catch LearnerRoutes::answered(at(handle), route, input, output) can Global{Read,Write}:
                length: noted(size, length)
                error reason: status(reason)

        # A route's version, its evidence and experience, and its losses and wins in the last gate that
        # changed it, against the trusted version and then against the current one.
        def route_state(handle: uintptr, route: i64, counts: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or counts.len != 7
            catch LearnerRoutes::standing(at(handle), route):
                state: given(counts, state[:])
                error reason: status(reason)

        # Write the learner's image, or answer that there is too little room. Either way `size`
        # receives the bytes it takes.
        def save(handle: uintptr, image: mutable view[u8], size: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or size.len != 1
            saved: darray[u8] = LearnerImage::saved(at(handle))
            size[0] <- saved.count.i64()
            return Small if saved.count > image.len
            for index, byte in saved.enumerate() |image|:
                image[index] <- byte
            Success

        def resume(image: view[u8], handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch LearnerImage::resumed(image):
                learner: settled(move learner, handle)
                error reason: status(reason)

export fn elisa_agent_keep_libraries(limit: i64, resident: mutable view[i64]) -> i32 = LearnerInterface::keep
export fn elisa_agent_learner_open(answer_bytes: i64, case_bytes: i64, confidence: f64, screening: f64, learner: mutable view[uintptr]) -> i32 = LearnerInterface::open
export fn elisa_agent_learner_close(learner: uintptr) -> void = LearnerInterface::close
export fn elisa_agent_learner_library(learner: uintptr, path: cstr, fits: u32, number: mutable view[i64]) -> i32 = LearnerInterface::library
export fn elisa_agent_learner_route(learner: uintptr, version: i64, judge: i64, number: mutable view[i64]) -> i32 = LearnerInterface::route
export fn elisa_agent_learner_record(learner: uintptr, route: i64, input: view[u8], label: view[u8], standing: i32, number: mutable view[i64]) -> i32 = LearnerInterface::record
export fn elisa_agent_learner_screen(learner: uintptr, route: i64, count: i64, tolerance: f64, counts: mutable view[i64]) -> i32 = LearnerInterface::screen
export fn elisa_agent_learner_gate(learner: uintptr, routes: view[i64], versions: view[i64], max_losses: i64, install: u32, counts: mutable view[i64]) -> i32 = LearnerInterface::gate
export fn elisa_agent_learner_consolidate(learner: uintptr, route: i64, fitter: i64, cases: view[i64], max_losses: i64, counts: mutable view[i64]) -> i32 = LearnerInterface::consolidate
export fn elisa_agent_learner_evict(learner: uintptr, cases: view[i64], needed: i64, forced: u32, counts: mutable view[i64], lost: mutable view[i64]) -> i32 = LearnerInterface::evict
export fn elisa_agent_learner_answer(learner: uintptr, route: i64, input: view[u8], output: mutable view[u8], size: mutable view[i64]) -> i32 = LearnerInterface::answer
export fn elisa_agent_learner_route_state(learner: uintptr, route: i64, counts: mutable view[i64]) -> i32 = LearnerInterface::route_state
export fn elisa_agent_learner_save(learner: uintptr, image: mutable view[u8], size: mutable view[i64]) -> i32 = LearnerInterface::save
export fn elisa_agent_learner_resume(image: view[u8], learner: mutable view[uintptr]) -> i32 = LearnerInterface::resume
