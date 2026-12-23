"""
The C interface of a learner of relevance (THEORY §53). Told which actions were good in which observations, it carries
each judgement to every observation that agrees on the components that matter, and finds out which those are.

An observation is a row of readings, one for each component, and an action a number, none of them negative. `always`
names the components whose readings split the problem, each combination learned by itself, and with `apart` in the
rule each action is too. `ordered` names those whose larger or smaller readings may be preferred; the learner finds
out which.

`relevance_open` gives a handle to a learner the library holds until `relevance_close`. `relevance_judge` learns from
rows of readings, an action and a verdict for each, 1 for good and 0 for bad. `relevance_votes` gives for each row
two weights, for and against its action. `relevance_decide` takes one of the actions offered, a row for each: one
believed good, the furthest in the preferred directions and then by the widest majority, or a guess among those that
no majority believes bad. `relevance_prefer` tells that an action was chosen in the first row before the same action
in each of the others, from which the directions are learned, and `relevance_directions` gives for each ordered
component a weight above zero where larger readings are preferred and below where smaller ones are.
`relevance_surviving` tells how many sets of components still vote on an action in an observation, and
`relevance_taught` how many judgements and preferences the learner was given. `relevance_save` and
`relevance_resume` write and read a learner as bytes. A failed call teaches nothing.

A learner takes one call at a time, and different learners may run on different threads.
"""
include "../handles.elisa.inc"
include "../../learning/relevance/image.elisa.inc"

struct ElisaAgentRelevance layout(c):
    # The share of its weight that a set keeps at each contradiction, below 1, and the share of the best set's weight
    # below which a set is dropped, above 0 and below 1.
    keep: f64
    negligible: f64
    # The most components one set reads.
    largest: i64
    seed: u64
    # Flags: weigh sets by the odds that they are right, and learn each action by itself.
    odds: u32
    apart: u32

module RelevanceInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Damaged: i32 = 86
        const Small: i32 = 87

        def status(reason: EpisodeError) -> i32:
            match reason:
                EpisodeError.ResourceLimit: 88
                _: Shape

        def noted(output: mutable view[i64], value: i64) -> i32 can[Abort.Panic]:
            output[0] <- value
            Success

        # The rows of `codes` in which no majority believes the action bad.
        def rival_rows(state: mutable RelevanceKnown&, codes: view[i64], action: i64) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            rivals: darray[i64] =
                asked: darray[i64] = [action for _ in 0..<codes.len / state.components.count]
                try Relevances::rivals(state, codes, asked[:])
            for place in rivals |read: darray[i64] = []| -> read:
                read.extend(codes[place.usize() * state.components.count:(place.usize() + 1) * state.components.count])

        def preferred(state: mutable RelevanceKnown&, codes: view[i64], action: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if state.components.count == 0 or codes.len < state.components.count or codes.len % state.components.count != 0
            signs: darray[i64] = |state|
                read: darray[i64] = try rival_rows(state, codes[state.components.count:], action)
                Relevances::signs(state, codes[:state.components.count], read[:])
            try Relevances::prefer(state, signs[:])

        # Whatever makes a learner grow is given the learner whole, as `Handles::at` asks.
        def judged(learner: mutable RelevanceLearner&, codes: view[i64], actions: view[i64], good: view[u8]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Relevances::judge(&learner.state, codes, actions, good)

        def weighed(learner: mutable RelevanceLearner&, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Relevances::votes(&learner.state, codes, actions, tallies)

        def decided(learner: mutable RelevanceLearner&, codes: view[i64], actions: view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try Relevances::decide(&learner.state, codes, actions)

        def informed(learner: mutable RelevanceLearner&, codes: view[i64], action: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try preferred(&learner.state, codes, action)

    public:
        def open(rule: ElisaAgentRelevance&, components: i64, always: view[i64], ordered: view[i64], handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle.len != 1 or components < 0 or rule.largest < 0
            catch Relevances::opened(RelevanceComponents{count: components.usize(), always: always.clone(), ordered: ordered.clone(), apart: rule.apart != 0}, rule.largest.usize(), rule.keep, rule.negligible, rule.odds != 0, rule.seed):
                learner: Handles::settled[RelevanceLearner](move learner, handle)
                error reason: status(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[RelevanceLearner](handle)

        def judge(handle: uintptr, codes: view[i64], actions: view[i64], good: view[u8]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch judged(Handles::at[RelevanceLearner](handle), codes, actions, good):
                _: Success
                error reason: status(reason)

        def votes(handle: uintptr, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch weighed(Handles::at[RelevanceLearner](handle), codes, actions, tallies):
                _: Success
                error reason: status(reason)

        def decide(handle: uintptr, codes: view[i64], actions: view[i64], chosen: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or chosen.len != 1
            catch decided(Handles::at[RelevanceLearner](handle), codes, actions):
                place: noted(chosen, place)
                error reason: status(reason)

        def prefer(handle: uintptr, codes: view[i64], action: i64) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0
            catch informed(Handles::at[RelevanceLearner](handle), codes, action):
                _: Success
                error reason: status(reason)

        def directions(handle: uintptr, weights: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or weights.len != Handles::at[RelevanceLearner](handle).state.components.ordered.count
            for component in 0..<weights.len |weights|:
                weights[component] <- Relevances::direction(Handles::at[RelevanceLearner](handle).state, component)
            Success

        def surviving(handle: uintptr, codes: view[i64], action: i64, count: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or count.len != 1
            catch Relevances::surviving(Handles::at[RelevanceLearner](handle).state, codes, action):
                sets: noted(count, sets.i64())
                error reason: status(reason)

        def taught(handle: uintptr, counts: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle == 0 or counts.len != 2
            counts[0] <- RelevanceParts::judgements(Handles::at[RelevanceLearner](handle).state).i64()
            counts[1] <- Handles::at[RelevanceLearner](handle).state.preferences
            Success

        # Write the learner's image, or answer that there is too little room. Either way `size` receives the bytes
        # it takes.
        def save(handle: uintptr, image: mutable view[u8], size: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle == 0 or size.len != 1
            saved: darray[u8] = RelevanceImage::saved(Handles::at[RelevanceLearner](handle).state)
            size[0] <- saved.count.i64()
            return Small if saved.count > image.len
            for index, byte in saved.enumerate() |image|:
                image[index] <- byte
            Success

        def resume(image: view[u8], handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if handle.len != 1
            catch RelevanceImage::resumed(image):
                learner: Handles::settled[RelevanceLearner](move learner, handle)
                error _: Damaged

export type ElisaAgentRelevance
export fn elisa_agent_relevance_open(rule: ElisaAgentRelevance&, components: i64, always: view[i64], ordered: view[i64], relevance: mutable view[uintptr]) -> i32 = RelevanceInterface::open
export fn elisa_agent_relevance_close(relevance: uintptr) -> void = RelevanceInterface::close
export fn elisa_agent_relevance_judge(relevance: uintptr, codes: view[i64], actions: view[i64], good: view[u8]) -> i32 = RelevanceInterface::judge
export fn elisa_agent_relevance_votes(relevance: uintptr, codes: view[i64], actions: view[i64], tallies: mutable view[f64]) -> i32 = RelevanceInterface::votes
export fn elisa_agent_relevance_decide(relevance: uintptr, codes: view[i64], actions: view[i64], chosen: mutable view[i64]) -> i32 = RelevanceInterface::decide
export fn elisa_agent_relevance_prefer(relevance: uintptr, codes: view[i64], action: i64) -> i32 = RelevanceInterface::prefer
export fn elisa_agent_relevance_directions(relevance: uintptr, weights: mutable view[f64]) -> i32 = RelevanceInterface::directions
export fn elisa_agent_relevance_surviving(relevance: uintptr, codes: view[i64], action: i64, count: mutable view[i64]) -> i32 = RelevanceInterface::surviving
export fn elisa_agent_relevance_taught(relevance: uintptr, counts: mutable view[i64]) -> i32 = RelevanceInterface::taught
export fn elisa_agent_relevance_save(relevance: uintptr, image: mutable view[u8], size: mutable view[i64]) -> i32 = RelevanceInterface::save
export fn elisa_agent_relevance_resume(image: view[u8], relevance: mutable view[uintptr]) -> i32 = RelevanceInterface::resume
