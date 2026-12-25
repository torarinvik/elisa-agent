"""
The worlds outside Elisa that an inquiring learner runs against (THEORY §54): a library that exports `nca_world_v1`, or a
function of the caller's with a context of its own.

A world is `nca_world_v1(step, chosen, rows, room) -> i64`; a function takes its context before these. With `chosen` negative
it writes the step's offers into `rows`, each an action number followed by one code per probe, and returns how many: -1 when
the world has ended, or -2 minus the entries it needs when `room` is short. With `chosen` the index of an offer it returns 1
when that offer is good, 0 when it is bad and -1 on failure. Action numbers and codes are non-negative.
"""
include "../experts.elisa.inc"
include "../graphs/slots.elisa.inc"
include "../retention/replay.elisa.inc"
include "../retention/testing.elisa.inc"
include "../public/inquiring/inquirers.elisa"

struct ForeignWorld:
    entry: void&
    # A library is given none.
    context: uintptr?

extend Native:
    public:
        # Open the world library at `path` and run the learner through so many of its steps from `first` on.
        def run_world(learner: mutable InquiryLearner&, path: view[u8], first: i64, most: usize) -> darray[JudgedStep] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            world: Loaded =
                found: Loaded? = load(try library_path(path), "nca_world_v1") can Global{Read,Write}
                get found else raise EpisodeError.Unavailable
            try InquiryWorlds::run(learner, ForeignWorld{entry: world.step, context: null}, first, most)

module InquiryWorlds:
    private:
        const Ended: i64 = -1

        def answered(world: ForeignWorld, step: i64, chosen: i64, rows: mutable view[i64], room: usize) -> i64 can[Unsafe.PointerCast, Unsafe.PointerArithmetic, Abort.Panic]:
            if world.context is context:
                world.entry.call_as[fn(uintptr, i64, i64, mutable i64&, usize) -> i64](context, step, chosen, &rows[0], room)
            else:
                world.entry.call_as[fn(i64, i64, mutable i64&, usize) -> i64](step, chosen, &rows[0], room)

        # What the world writes of a step's offers, asked again with more room when it needs it.
        def written(world: ForeignWorld, step: i64, probes: usize) -> (count: i64, rows: darray[i64]) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            while true |room: usize = 8 * (1 + probes), rows: darray[i64] = [], count: i64 = 0| -> (count, rows):
                rows <- [0 for _ in 0..<room]
                count <- answered(world, step, -1, rows[:], room)
                break if count >= Ended
                room <- max((-2 - count).usize(), 2 * room if (-2 - count).usize() <= room else 0)

        handler static Asked(world: ForeignWorld, probes: usize) for InquiryWorld:
            def offers(step: i64) -> OfferedActions error[InquiryError]:
                found = written(world, step, probes) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                return OfferedActions{} if found.count == Ended
                raise InquiryError.World if found.count < 1 or found.count.usize() * (1 + probes) > found.rows.count or (any entry in found.rows[0:found.count.usize() * (1 + probes)] where entry < 0)
                OfferedActions{actions: [found.rows[offer * (1 + probes)] for offer in 0..<found.count.usize()], readings: [found.rows[offer * (1 + probes) + 1 + probe] for offer in 0..<found.count.usize() for probe in 0..<probes]}

            def good(step: i64, chosen: usize) -> bool error[InquiryError]:
                verdict: i64 =
                    # The world gets a valid address even when it has no rows to write.
                    unused: mutable i64[1] = [0]
                    answered(world, step, chosen.i64(), unused[:], 0) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                raise InquiryError.World if verdict != 0 and verdict != 1
                verdict == 1

    public:
        def reported(reason: InquiryError) -> EpisodeError:
            match reason:
                InquiryError.Malformed: EpisodeError.InvalidContract
                InquiryError.World: EpisodeError.InvalidResponse
                InquiryError.TooLarge: EpisodeError.ResourceLimit

        # Runs the learner through so many of the world's steps from `first` on.
        def run(learner: mutable InquiryLearner&, world: ForeignWorld, first: i64, most: usize) -> darray[JudgedStep] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can InquiryWorld with Asked(world, learner.state.settings.probes):
                return
                    catch Inquirers::run(learner, first, most):
                        steps: steps
                        error reason: raise reported(reason)
