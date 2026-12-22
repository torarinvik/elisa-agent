"""
The worlds an inquiring learner runs against: a library that exports `nca_world_v1`, or a
function of the caller's with a context of its own (THEORY §54). Both answer as
inquiry_loop.elisa.inc describes.
"""
include "../experts.elisa.inc"
include "../graphs/slots.elisa.inc"
include "../retention/replay.elisa.inc"
include "../retention/testing.elisa.inc"
include "estimation/partitions.elisa"
include "./probe_costs.elisa.inc"
include "./sameness.elisa.inc"
include "./relevance_state.elisa.inc"
include "./turn_alignment.elisa.inc"
include "./view_growth.elisa.inc"
include "./inquiry_loop.elisa.inc"
include "./indexed_inquiry.elisa.inc"
include "./relevance_replay.elisa.inc"

extern log(x: f64) -> f64
extern pow(base: f64, exponent: f64) -> f64
extern sqrt(x: f64) -> f64

module InquiryWorlds:
    public:
        # `nca_world_v1` with the caller's context before its arguments.
        handler static CalledWorld(entry: void&, context: uintptr) for InquiryWorld:
            def offers(step: i64, rows: mutable view[i64]) -> i64:
                entry.call_as[fn(uintptr, i64, i64, mutable i64&, usize) -> i64](context, step, -1, &rows[0], rows.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

            def verdict(step: i64, chosen: i64) -> i64:
                # The callback gets a valid address even when it has no rows to write.
                unused: mutable i64 = 0
                entry.call_as[fn(uintptr, i64, i64, mutable i64&, usize) -> i64](context, step, chosen, &unused, 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        # The settings and buffers a run may start from: every turn places probes, the first none anew.
        def check(settings: InquiryLoop::Inquirer&, view: view[i64], length: i64, actions: usize, verdicts: usize, taken: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                settings.probes < 1 or settings.largest < 1 or not (settings.keep >= 0.0 and settings.keep < 1.0) or not (settings.price >= 0.0) or view.len != settings.probes
                length < 0 or length.usize() > settings.probes or actions != verdicts or taken != 1
                any probe in view[0..<length.usize()] where probe < 0 or probe.usize() >= settings.probes
                settings.turns.len == 0 or settings.turns.len % settings.probes != 0 or any place in settings.turns where place < 0 or place.usize() >= settings.probes
                any place in 0..<settings.probes where settings.turns[place] != place.i64()

        def inquire_called(entry: void&, context: uintptr, settings: InquiryLoop::Inquirer&, seed: u64, view: mutable view[i64], length: usize, steps: mutable InquiryLoop::ChosenSteps&) -> (held: usize, taken: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can InquiryWorld with CalledWorld(entry, context):
                try InquiryLoop::run(settings, seed, view, length, steps)

extend Native:
    public:
        # Opens the world library at `path` and runs the learner against it (InquiryLoop::run).
        def inquire_world(path: view[u8], settings: InquiryLoop::Inquirer&, seed: u64, view: mutable view[i64], length: usize, steps: mutable InquiryLoop::ChosenSteps&) -> (held: usize, taken: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            world: Loaded =
                found: Loaded? = load(try library_path(path), "nca_world_v1") can Global{Read,Write}
                get found else raise EpisodeError.Unavailable
            can InquiryWorld with InquiryLoop::LibraryWorld(world.step):
                try InquiryLoop::run(settings, seed, view, length, steps)
