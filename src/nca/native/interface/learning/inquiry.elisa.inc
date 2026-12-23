"""
The C interface of an inquiring learner run against a world (THEORY §54): it chooses among
the actions each step offers, learns from the verdict, and finds which readings to look at.

`inquiry_library` runs it against a library that exports `nca_world_v1`, whose path is
given, and `inquiry_function` against a function of the caller's, given as an address:
`int64_t world(void *context, int64_t step, int64_t chosen, int64_t *rows, size_t room)`.
With `chosen` -1 the function writes the step's offers to `rows`, each an action number
followed by one code for each probe, none negative, and answers how many: -1 where the
world has ended, or -2 minus the entries needed where `room` is too small. Otherwise it
answers 1 where offer `chosen` is good and 0 where it is not. It must not unwind.

`turns` holds one or more rows, each naming for every probe the one read in its place, the
first naming each itself. `view` has room for every probe; its first `counts[0]` are looked
at from the start. A step of the run fills an entry of `actions` and of `verdicts`, one byte
each. Afterwards `counts` holds the probes looked at, now in `view`, and the steps taken
before the world ended. The same seed and world give the same run. A run against a library
counts as a call that asks a library; one against a function may run beside any other.
"""
include "../../learning/inquiry_worlds.elisa.inc"

struct ElisaAgentInquiry layout(c):
    # The weight a judgement keeps where a rule was contradicted, below 1, and the price of a class of situations.
    keep: f64
    price: f64
    # The most probes one rule reads. Below, -1 stands for no limit.
    largest: i64
    # The most probes to look at, and how many outside them are weighed in full each time.
    limit: i64
    shortlist: i64
    seed: u64
    # Flags: weigh rules by their odds, add probes in pairs, prefer the coarsest probe, drop probes no
    # longer needed, and take turned situations that are judged alike for one.
    odds: u32
    pairs: u32
    coarsest: u32
    sheds: u32
    alike: u32
    reserved: u32

module InquiryInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20

        def status(reason: EpisodeError) -> i32:
            match reason:
                EpisodeError.InvalidContract: Shape
                EpisodeError.Unavailable: 84
                EpisodeError.ReleaseFailed: 84
                EpisodeError.ResourceLimit: 88
                _: 85

        def inquirer(rule: ElisaAgentInquiry&, probes: usize, turns: view[i64]) -> InquiryLoop::Inquirer:
            InquiryLoop::Inquirer{probes: probes, largest: rule.largest, keep: rule.keep, odds: rule.odds != 0, price: rule.price, limit: rule.limit, pairs: rule.pairs != 0, coarsest: rule.coarsest != 0, sheds: rule.sheds != 0, alike: rule.alike != 0, shortlist: rule.shortlist, turns: turns}

        def spelled(path: cstr) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            spelling: mutable darray[u8] = darray[u8](path[:])
            spelling <- spelling.push(0)
            spelling

        def ran(path: cstr, entry: void&?, context: uintptr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> (held: usize, taken: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counts.len != 2 or rule.reserved != 0 or rule.limit < -1 or rule.shortlist < -1
            settings: InquiryLoop::Inquirer = inquirer(rule, view.len, turns)
            try InquiryWorlds::check(settings, view, counts[0], actions.len, verdicts.len, 1)
            steps: mutable InquiryLoop::ChosenSteps = InquiryLoop::ChosenSteps{actions: actions, verdicts: verdicts}
            if entry is world:
                try InquiryWorlds::inquire_called(world, context, settings, rule.seed, view, counts[0].usize(), steps)
            else:
                spelling: darray[u8] = spelled(path)
                try Native::inquire_world(spelling[:], settings, rule.seed, view, counts[0].usize(), steps) can Global{Read,Write}

        def noted(counts: mutable view[i64], held: usize, taken: usize) -> i32 can[Abort.Panic]:
            counts[0] <- held.i64()
            counts[1] <- taken.i64()
            Success

    public:
        def library(path: cstr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = catch ran(path, null, 0, rule, turns, view, actions, verdicts, counts) can Global{Read,Write}:
                done: noted(counts, done.held, done.taken)
                error reason: status(reason)
            LibraryTurns::ended() can Global{Read,Write}
            answer

        def function(world: uintptr, context: uintptr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if world == 0
            catch ran("", (world.cast[void&] can Unsafe.PointerCast), context, rule, turns, view, actions, verdicts, counts) can Global{Read,Write}:
                done: noted(counts, done.held, done.taken)
                error reason: status(reason)

export type ElisaAgentInquiry
export fn elisa_agent_inquiry_library(path: cstr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 = InquiryInterface::library
export fn elisa_agent_inquiry_function(world: uintptr, context: uintptr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 = InquiryInterface::function
