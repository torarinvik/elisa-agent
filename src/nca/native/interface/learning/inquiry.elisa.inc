"""
The C interface of an inquiring learner (THEORY §54). It is told which actions were good in which situations,
finds the few readings that this depends on, and later says from those alone what speaks for an action.

A situation is a row of codes, one for each probe, none negative; an action is any number that is not negative.
`turns` holds one or more rows, each naming for every probe the one read in its place, the first naming each
itself. A learner may find that one action is another turned, or that turned situations are judged alike.

`inquiry_open` gives a handle to a learner the library holds until `inquiry_close`. It looks at the probes of
`view` from the start, often none. `inquiry_judge` learns from rows of `codes`, an action and a verdict for
each, 1 for good and 0 for bad. `inquiry_votes` gives for each row two weights, for and against its action.
`inquiry_decide` takes one of the actions offered, a row for each: the one believed good by the widest
majority, or a guess among those that no majority believes bad. `inquiry_looks` names the probes that are read
to judge an action: `counts` receives how many, and `inquiry_weigh` gives the two weights from their codes
alone. `inquiry_view` gives the probes looked at, and in `counts` how many there are and how many judgements
were made. `inquiry_offers` tells what the learner may look at next: `cost` receives what the view leaves
unexplained, and `offers` what it would leave with each probe looked at as well. `inquiry_unmet` counts the
sets of at most `together` probes that read in a situation what they read in none where the action was good.
`inquiry_save` and `inquiry_resume` write and read a learner as bytes.

`inquiry_run_library` runs a learner against a library that exports `nca_world_v1`, whose path is given, and
`inquiry_run_function` against a function of the caller's, given as an address:
`int64_t world(void *context, int64_t step, int64_t chosen, int64_t *rows, size_t room)`.
With `chosen` -1 the function writes the step's offers to `rows`, each an action number followed by one code
for each probe, and answers how many: -1 where the world has ended, or -2 minus the entries needed where
`room` is too small. Otherwise it answers 1 where offer `chosen` is good and 0 where it is not. It must not
unwind. The world's steps are counted from `first`. A step fills an entry of `actions` and of `verdicts`, one
byte each, and `taken` receives the steps taken before the world ended. The same seed and world give the same
run.

`inquiry_library` and `inquiry_function` do the same with a learner of their own for that one run. `view` has
room for every probe; its first `counts[0]` are looked at from the start. Afterwards `counts` holds the probes
looked at, now in `view`, and the steps taken.

A learner takes one call at a time, and different learners may run on different threads. A run against a library
counts as a call that asks a library; one against a function may run beside any other.
"""
include "../handles.elisa.inc"
include "../library_turns.elisa.inc"
include "../../learning/inquiry_worlds.elisa.inc"
include "../../learning/inquiry_image.elisa.inc"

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
    # longer needed, take turned situations that are judged alike for one, and hold that one action is another
    # turned until chance no longer explains the difference.
    odds: u32
    pairs: u32
    coarsest: u32
    sheds: u32
    alike: u32
    steady: u32

module InquiryInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Damaged: i32 = 86
        const Small: i32 = 87

        def status(reason: EpisodeError) -> i32:
            match reason:
                EpisodeError.InvalidContract: Shape
                EpisodeError.Unavailable: 84
                EpisodeError.ReleaseFailed: 84
                EpisodeError.ResourceLimit: 88
                _: 85

        def made(rule: ElisaAgentInquiry&, probes: i64, turns: view[i64], view: view[i64]) -> InquiryLearner error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if probes < 1 or rule.largest < 0
            ways: InquiryWays = InquiryWays{odds: rule.odds != 0, pairs: rule.pairs != 0, coarsest: rule.coarsest != 0, sheds: rule.sheds != 0, alike: rule.alike != 0, steady: rule.steady != 0}
            try Inquiries::opened(InquirySettings{probes: probes.usize(), largest: rule.largest.usize(), keep: rule.keep, price: rule.price, limit: rule.limit, shortlist: rule.shortlist, actions: -1, ways: ways}, turns, view, rule.seed)

        def spelled(path: cstr) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            spelling: mutable darray[u8] = darray[u8](path[:])
            spelling <- spelling.push(0)
            spelling

        def numbered(output: mutable view[i64], values: view[i64]) -> i32 can[Abort.Panic]:
            requires output.len >= values.len
            for index, value in values.enumerate() |output|:
                output[index] <- value
            Success

        def counted(output: mutable view[i64], first: usize, second: usize) -> i32 can[Abort.Panic]:
            output[0] <- first.i64()
            output[1] <- second.i64()
            Success

        # Run a learner against the library at `path`, or where it is given against a function.
        def ran(learner: mutable InquiryLearner&, path: cstr, entry: void&?, context: uintptr, first: i64, actions: mutable view[i64], verdicts: mutable view[u8]) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            steps: mutable InquiryLoop::ChosenSteps = InquiryLoop::ChosenSteps{actions: actions, verdicts: verdicts}
            if entry is world:
                try InquiryWorlds::run_called(&learner.state, world, context, first, &steps)
            else:
                spelling: darray[u8] = spelled(path)
                try Native::run_world(&learner.state, spelling[:], first, &steps) can Global{Read,Write}

        # The same with a learner made for the run.
        def ran_once(path: cstr, entry: void&?, context: uintptr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counts.len != 2 or counts[0] < 0 or counts[0].usize() > view.len
            learner: mutable InquiryLearner = try made(rule, view.len.i64(), turns, view[:counts[0].usize()])
            taken: usize = try ran(&learner, path, entry, context, 0, actions, verdicts) can Global{Read,Write}
            _ = numbered(view, learner.state.view[:])
            counted(counts, learner.state.view.count, taken)

        def noted(taken: mutable view[i64], steps: usize) -> i32 can[Abort.Panic]:
            taken[0] <- steps.i64()
            Success

        # Whatever makes a learner grow is given the learner whole, as `Handles::at` asks.
        def judged(learner: mutable InquiryLearner&, codes: view[i64], actions: view[i64], good: view[u8]) -> bool error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Inquiries::judge(&learner.state, codes, actions, good)

        def weighed(learner: mutable InquiryLearner&, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Inquiries::votes(&learner.state, codes, actions, tallies)

        def looked(learner: mutable InquiryLearner&, action: i64, codes: view[i64], tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Inquiries::votes_looked(&learner.state, action, codes, tallies)

        def decided(learner: mutable InquiryLearner&, codes: view[i64], actions: view[i64]) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try InquiryLoop::decide(&learner.state, codes, actions)

        def unmet_sets(learner: mutable InquiryLearner&, codes: view[i64], action: i64, together: usize) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Inquiries::unmet(&learner.state, codes, action, together)

    public:
        def open(rule: ElisaAgentInquiry&, probes: i64, turns: view[i64], view: view[i64], handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch made(rule, probes, turns, view):
                learner: Handles::settled[InquiryLearner](move learner, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[InquiryLearner](handle)

        def judge(handle: uintptr, codes: view[i64], actions: view[i64], good: view[u8]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch judged(Handles::at[InquiryLearner](handle), codes, actions, good):
                _: Success
                error reason: status(reason)

        def votes(handle: uintptr, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch weighed(Handles::at[InquiryLearner](handle), codes, actions, tallies):
                _: Success
                error reason: status(reason)

        def decide(handle: uintptr, codes: view[i64], actions: view[i64], chosen: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or chosen.len != 1
            catch decided(Handles::at[InquiryLearner](handle), codes, actions):
                place: noted(chosen, place)
                error reason: status(reason)

        # Write the probes read for the action, or answer that there is too little room. Either way `count`
        # receives how many there are.
        def looks(handle: uintptr, action: i64, probes: mutable view[i64], count: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or count.len != 1
            read: darray[i64] = Inquiries::looks(Handles::at[InquiryLearner](handle).state, action)
            count[0] <- read.count.i64()
            Small if read.count > probes.len else numbered(probes, read[:])

        def weigh(handle: uintptr, action: i64, codes: view[i64], tallies: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or tallies.len != 2 or any code in codes where code < 0
            catch looked(Handles::at[InquiryLearner](handle), action, codes, tallies):
                _: Success
                error reason: status(reason)

        def look(handle: uintptr, view: mutable view[i64], counts: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or counts.len != 2
            _ = counted(counts, Handles::at[InquiryLearner](handle).state.view.count, InquiryParts::judgements(Handles::at[InquiryLearner](handle).state))
            Small if Handles::at[InquiryLearner](handle).state.view.count > view.len else numbered(view, Handles::at[InquiryLearner](handle).state.view[:])

        def offers(handle: uintptr, offered: mutable view[f64], cost: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or cost.len != 1 or offered.len != Handles::at[InquiryLearner](handle).state.settings.probes
            cost[0] <- InquiryGrowth::offers(Handles::at[InquiryLearner](handle).state, offered)
            Success

        def unmet(handle: uintptr, codes: view[i64], action: i64, together: i64, count: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or count.len != 1 or together < 0
            catch unmet_sets(Handles::at[InquiryLearner](handle), codes, action, together.usize()):
                sets: noted(count, sets)
                error reason: status(reason)

        def run_library(handle: uintptr, path: cstr, first: i64, actions: mutable view[i64], verdicts: mutable view[u8], taken: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or taken.len != 1
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = catch ran(Handles::at[InquiryLearner](handle), path, null, 0, first, actions, verdicts) can Global{Read,Write}:
                steps: noted(taken, steps)
                error reason: status(reason)
            LibraryTurns::ended() can Global{Read,Write}
            answer

        def run_function(handle: uintptr, world: uintptr, context: uintptr, first: i64, actions: mutable view[i64], verdicts: mutable view[u8], taken: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if handle == 0 or world == 0 or taken.len != 1
            catch ran(Handles::at[InquiryLearner](handle), "", (world.cast[void&] can Unsafe.PointerCast), context, first, actions, verdicts) can Global{Read,Write}:
                steps: noted(taken, steps)
                error reason: status(reason)

        def save(handle: uintptr, image: mutable view[u8], size: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or size.len != 1
            saved: darray[u8] = InquiryImage::saved(Handles::at[InquiryLearner](handle).state)
            size[0] <- saved.count.i64()
            return Small if saved.count > image.len
            for index, byte in saved.enumerate() |image|:
                image[index] <- byte
            Success

        def resume(image: view[u8], handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch InquiryImage::resumed(image):
                learner: Handles::settled[InquiryLearner](move learner, handle)
                error _: Damaged

        def library(path: cstr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            LibraryTurns::begun() can Global{Read,Write}
            answer: i32 = catch ran_once(path, null, 0, rule, turns, view, actions, verdicts, counts) can Global{Read,Write}:
                done: done
                error reason: status(reason)
            LibraryTurns::ended() can Global{Read,Write}
            answer

        def function(world: uintptr, context: uintptr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if world == 0
            catch ran_once("", (world.cast[void&] can Unsafe.PointerCast), context, rule, turns, view, actions, verdicts, counts) can Global{Read,Write}:
                done: done
                error reason: status(reason)

export type ElisaAgentInquiry
export fn elisa_agent_inquiry_open(rule: ElisaAgentInquiry&, probes: i64, turns: view[i64], view: view[i64], inquiry: mutable view[uintptr]) -> i32 = InquiryInterface::open
export fn elisa_agent_inquiry_close(inquiry: uintptr) -> void = InquiryInterface::close
export fn elisa_agent_inquiry_judge(inquiry: uintptr, codes: view[i64], actions: view[i64], good: view[u8]) -> i32 = InquiryInterface::judge
export fn elisa_agent_inquiry_votes(inquiry: uintptr, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> i32 = InquiryInterface::votes
export fn elisa_agent_inquiry_decide(inquiry: uintptr, codes: view[i64], actions: view[i64], chosen: mutable view[i64]) -> i32 = InquiryInterface::decide
export fn elisa_agent_inquiry_looks(inquiry: uintptr, action: i64, probes: mutable view[i64], count: mutable view[i64]) -> i32 = InquiryInterface::looks
export fn elisa_agent_inquiry_weigh(inquiry: uintptr, action: i64, codes: view[i64], tallies: mutable view[f64]) -> i32 = InquiryInterface::weigh
export fn elisa_agent_inquiry_view(inquiry: uintptr, view: mutable view[i64], counts: mutable view[i64]) -> i32 = InquiryInterface::look
export fn elisa_agent_inquiry_offers(inquiry: uintptr, offers: mutable view[f64], cost: mutable view[f64]) -> i32 = InquiryInterface::offers
export fn elisa_agent_inquiry_unmet(inquiry: uintptr, codes: view[i64], action: i64, together: i64, count: mutable view[i64]) -> i32 = InquiryInterface::unmet
export fn elisa_agent_inquiry_run_library(inquiry: uintptr, path: cstr, first: i64, actions: mutable view[i64], verdicts: mutable view[u8], taken: mutable view[i64]) -> i32 = InquiryInterface::run_library
export fn elisa_agent_inquiry_run_function(inquiry: uintptr, world: uintptr, context: uintptr, first: i64, actions: mutable view[i64], verdicts: mutable view[u8], taken: mutable view[i64]) -> i32 = InquiryInterface::run_function
export fn elisa_agent_inquiry_save(inquiry: uintptr, image: mutable view[u8], size: mutable view[i64]) -> i32 = InquiryInterface::save
export fn elisa_agent_inquiry_resume(image: view[u8], inquiry: mutable view[uintptr]) -> i32 = InquiryInterface::resume
export fn elisa_agent_inquiry_library(path: cstr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 = InquiryInterface::library
export fn elisa_agent_inquiry_function(world: uintptr, context: uintptr, rule: ElisaAgentInquiry&, turns: view[i64], view: mutable view[i64], actions: mutable view[i64], verdicts: mutable view[u8], counts: mutable view[i64]) -> i32 = InquiryInterface::function
