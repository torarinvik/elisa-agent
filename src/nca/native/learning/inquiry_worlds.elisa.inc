"""
The worlds an inquiring learner runs against: a library that exports `nca_world_v1`, or a
function of the caller's with a context of its own (THEORY §54). Both answer as
inquiry_loop.elisa.inc describes.
"""
include "../experts.elisa.inc"
include "../graphs/slots.elisa.inc"
include "../retention/replay.elisa.inc"
include "../retention/testing.elisa.inc"
include "./inquiry_loop.elisa.inc"

extend Native:
    public:
        # Open the world library at `path` and run the learner through the world's steps from `first` on
        # (InquiryLoop::run).
        def run_world(state: mutable InquiryState&, path: view[u8], first: i64, steps: mutable InquiryLoop::ChosenSteps&) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if not InquiryWorlds::runs(state, first, steps)
            world: Loaded =
                found: Loaded? = load(try library_path(path), "nca_world_v1") can Global{Read,Write}
                get found else raise EpisodeError.Unavailable
            can InquiryWorld with InquiryLoop::LibraryWorld(world.step):
                try InquiryLoop::run(state, first, steps)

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

        # Run the learner through the world's steps from `first` on (InquiryLoop::run).
        def run_called(state: mutable InquiryState&, entry: void&, context: uintptr, first: i64, steps: mutable InquiryLoop::ChosenSteps&) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if not runs(state, first, steps)
            can InquiryWorld with CalledWorld(entry, context):
                try InquiryLoop::run(state, first, steps)

        # Whether a learner can run and the steps have a verdict for each action.
        def runs(state: InquiryState&, first: i64, steps: InquiryLoop::ChosenSteps&) -> bool:
            first >= 0 and steps.actions.len == steps.verdicts.len and state.settings.probes > 0
