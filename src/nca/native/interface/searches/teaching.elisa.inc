"""
The C interface of teaching by takeover (THEORY §52, `teaching/`). The episodes, the teacher and the helpers are the
caller's; the learner owns what it was shown and the machine it makes of that.

Observations are the caller's numbers from 0 on, below 2^31, given in the order in which they are first met. A choice is
an action's number from 0 on, where 0 stands for no action, or -1 - h for whatever helper h answers.

`teaching_teach` lets a machine act through the caller's episodes, makes it anew after each takeover, and ends once
`clean` episodes in a row needed none or a limit is reached. `counts` receives the clean episodes in a row at the end, the
takeovers, the actions demonstrated, the questions asked, the episodes and the wrong actions that took effect. The
function is `int64_t ask(void *context, int64_t question, int64_t number, const int64_t *history, size_t count)`, where
the history has the observations of the episode so far. It must not unwind. An answer that the question does not allow
ends the teaching, which then answers 202.

    question   number    answer
    0                    0 or more; an episode begins
    1                    the next observation, or -1 where the episode is over
    2          helper    what it answers after the history: an action, -2 for nothing, or -3 for what is no action
    3                    the teacher's action after the history
    4          choice    whether the teacher lets it stand; asked instead of comparing with 3 if `judging`
    5                    how many steps pass before the teacher takes over; asked if `delayed`
    6          choice    0 or more; it takes effect
    7                    0 or more; the action that the teacher showed last takes effect
    8                    the teacher's action after a history that did not occur; asked if `answering`

`teaching_practise` lets a given machine act the same way until the teacher takes over once, and leaves the machine as it
is: `moves` has a state, an observation and the state it leads to for each move, and `answers` each state's choice. Its
rule takes no teacher who answers any history, and the limits on takeovers and states say nothing.

`teaching_merge` makes the machine that merging the states of given histories leaves. Those end at `ends` in `seen`, and
what is known after each observation is a row of numbers that ends at `told_ends` in `told`, an empty one for nothing: 1
if the action is limited to some choices and else 0, to how many, how many choices are known to be good, and then these:
the first, the good each with how often it was seen, and any known to be bad.

A machine is kept until `taught_close`. `taught_sizes` gives how many numbers its moves take and how many states it has,
and `taught_read` copies them: for each move a state, an observation and the state it leads to, and each state's choice.
State 0 is the first.

An apprentice learns from takeovers that are sometimes later than assumed. `apprentice_taken_over` shows it an episode:
the first `played` of the actions were its own, and -1 stands for one that was not shown. Unless it `asked` for the
takeover, the action `late` before its last is marked as bad. `apprentice_write` copies all it has learned as numbers,
which `apprentice_read` gives to a new one; if `words` is too small it answers 87, and `count` has what is needed.
"""
include "../../teaching/lessons.elisa.inc"
include "../../teaching/apprentices.elisa.inc"

struct ElisaAgentTeachingRule layout(c):
    clean: i64
    episodes: i64
    takeovers: i64
    states: i64
    helpers: i64
    # How many actions before a late takeover are evidence for nothing.
    unjudged: i64
    answering: u32
    delayed: u32
    judging: u32
    reserved: u32

struct ElisaAgentApprenticeRule layout(c):
    # How many of the learner's actions, up to the one marked, are not taken to be good.
    unjudged: i64
    # The marks that an action needs on a transition, and the share of its judgements there that they must exceed.
    needed: i64
    share: f64
    # The most times that marks are judged after one takeover.
    rounds: i64

module TeachingInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        handler static CalledTeacher(entry: void&, context: uintptr) for TeachingCaller:
            def ask(question: i64, number: i64, history: view[i64]) -> i64:
                nothing: i64 = 0
                words: i64& = &history[0] if history.len > 0 else &nothing
                entry.call_as[fn(uintptr, i64, i64, i64&, usize) -> i64](context, question, number, words, history.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def status(reason: TeachingError) -> i32:
            match reason:
                TeachingError.Malformed: Malformed
                TeachingError.Stopped: Stopped

        def machine_at(handle: uintptr) -> FinishedMachine& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[FinishedMachine&] can Unsafe.PointerCast

        def learner_at(handle: uintptr) -> mutable Apprenticeship& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable Apprenticeship&] can Unsafe.PointerCast

        def keep_machine(machine: FinishedMachine, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(FinishedMachine))
                assert address != 0
                _ =
                    place: mutable FinishedMachine& = address.cast[mutable FinishedMachine&] can Unsafe.PointerCast
                    place[0] <- move machine
                address
            Success

        def keep_learner(learner: Apprenticeship, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(Apprenticeship))
                assert address != 0
                _ =
                    place: mutable Apprenticeship& = learner_at(address)
                    place[0] <- move learner
                address
            Success

        def drop_machine(machine: FinishedMachine) -> void can[Memory.Release]:
            destroy machine

        def drop_learner(learner: Apprenticeship) -> void can[Memory.Release]:
            destroy learner

        def taught(rule: ElisaAgentTeachingRule&, ask: void&, context: uintptr, counts: mutable view[i64]) -> FinishedMachine error[TeachingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            teaching: mutable Teaching = Lessons::opened()
            _ = |teaching, counts|
                row: i64[6] =
                    told: TeachingCounts = try taught_by(&teaching, TeachingRule{clean: rule.clean, episodes: rule.episodes, takeovers: rule.takeovers, states: rule.states, helpers: rule.helpers, unjudged: rule.unjudged, answering: rule.answering != 0, delayed: rule.delayed != 0, judging: rule.judging != 0}, ask, context)
                    [told.run, told.takeovers, told.demonstrated, teaching.table.questions, told.episodes, told.mistakes]
                for place, count in row.enumerate() |counts|:
                    counts[place] <- count
            Machines::finished(&teaching.machine)

        def taught_by(teaching: mutable Teaching&, rule: TeachingRule, ask: void&, context: uintptr) -> TeachingCounts error[TeachingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can TeachingCaller with CalledTeacher(ask, context):
                return try Lessons::taught(teaching, rule)

        def practised(rule: ElisaAgentTeachingRule&, moves: view[i64], answers: view[i64], ask: void&, context: uintptr, counts: mutable view[i64]) -> void error[TeachingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            teaching: mutable Teaching = Lessons::opened()
            _ = |teaching, counts|
                row: i64[6] =
                    told: TeachingCounts = try practised_by(&teaching, TeachingRule{clean: rule.clean, episodes: rule.episodes, takeovers: 1, states: 1, helpers: rule.helpers, unjudged: rule.unjudged, answering: rule.answering != 0, delayed: rule.delayed != 0, judging: rule.judging != 0}, moves, answers, ask, context)
                    [told.run, told.takeovers, told.demonstrated, 0, told.episodes, told.mistakes]
                for place, count in row.enumerate() |counts|:
                    counts[place] <- count

        def practised_by(teaching: mutable Teaching&, rule: TeachingRule, moves: view[i64], answers: view[i64], ask: void&, context: uintptr) -> TeachingCounts error[TeachingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can TeachingCaller with CalledTeacher(ask, context):
                return try Lessons::practised(teaching, rule, moves, answers)

        def copy(words: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            for place, word in words.enumerate() |output|:
                output[place] <- word

    public:
        def teach(rule: ElisaAgentTeachingRule&, ask: uintptr, context: uintptr, counts: mutable view[i64], machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or counts.len != 6 or machine.len != 1 or rule.reserved != 0
            catch taught(rule, (ask.cast[void&] can Unsafe.PointerCast), context, counts):
                made: keep_machine(move made, machine)
                error reason: status(reason)

        def practise(rule: ElisaAgentTeachingRule&, moves: view[i64], answers: view[i64], ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or counts.len != 6 or rule.reserved != 0
            catch practised(rule, moves, answers, (ask.cast[void&] can Unsafe.PointerCast), context, counts):
                _: Success
                error reason: status(reason)

        def merge(seen: view[i64], ends: view[i64], told: view[i64], told_ends: view[i64], machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if machine.len != 1
            catch Lessons::merged(seen, ends, told, told_ends):
                made: keep_machine(move made, machine)
                error reason: status(reason)

        def sizes(machine: uintptr, sizes: mutable view[usize]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if machine == 0 or sizes.len != 2
            sizes[0] <- machine_at(machine).moves.count
            sizes[1] <- machine_at(machine).answers.count
            Success

        def read(machine: uintptr, moves: mutable view[i64], answers: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if machine == 0
            return Small if moves.len < machine_at(machine).moves.count or answers.len < machine_at(machine).answers.count
            copy(machine_at(machine).moves[:], moves)
            copy(machine_at(machine).answers[:], answers)
            Success

        def close(machine: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if machine == 0
            region place_scope:
                place: mutable FinishedMachine& = machine.cast[mutable FinishedMachine&] can Unsafe.PointerCast
                drop_machine(move place[0])
            free(machine.cast[heap void&] can Unsafe.PointerCast)

        def open_learner(rule: ElisaAgentApprenticeRule&, learner: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner.len != 1
            catch Apprentices::opened(ApprenticeRule{unjudged: rule.unjudged, needed: rule.needed, share: rule.share, rounds: rule.rounds}):
                made: keep_learner(move made, learner)
                error _: Malformed

        def close_learner(learner: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if learner == 0
            region place_scope:
                place: mutable Apprenticeship& = learner_at(learner)
                drop_learner(move place[0])
            free(learner.cast[heap void&] can Unsafe.PointerCast)

        def taken_over(learner: uintptr, seen: view[i64], actions: view[i64], played: i64, asked: u32, late: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner == 0
            catch Apprentices::taken_over(learner_at(learner), seen, actions, played, asked != 0, late):
                _: Success
                error _: Malformed

        def action(learner: uintptr, seen: view[i64], action: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner == 0 or action.len != 1
            action[0] <- Apprentices::action(learner_at(learner), seen)
            Success

        def machine_of(learner: uintptr, machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner == 0 or machine.len != 1
            keep_machine(Machines::finished(&learner_at(learner).machine), machine)

        def write_learner(learner: uintptr, words: mutable view[i64], count: mutable view[usize]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner == 0 or count.len != 1
            learned: darray[i64] = Apprentices::written(learner_at(learner))
            count[0] <- learned.count
            return Small if words.len < learned.count
            copy(learned[:], words)
            Success

        def read_learner(learner: uintptr, words: view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if learner == 0
            catch Apprentices::read(learner_at(learner), words):
                _: Success
                error _: Malformed

export type ElisaAgentTeachingRule
export type ElisaAgentApprenticeRule
export fn elisa_agent_teaching_teach(rule: ElisaAgentTeachingRule&, ask: uintptr, context: uintptr, counts: mutable view[i64], machine: mutable view[uintptr]) -> i32 = TeachingInterface::teach
export fn elisa_agent_teaching_practise(rule: ElisaAgentTeachingRule&, moves: view[i64], answers: view[i64], ask: uintptr, context: uintptr, counts: mutable view[i64]) -> i32 = TeachingInterface::practise
export fn elisa_agent_teaching_merge(seen: view[i64], ends: view[i64], told: view[i64], told_ends: view[i64], machine: mutable view[uintptr]) -> i32 = TeachingInterface::merge
export fn elisa_agent_taught_sizes(machine: uintptr, sizes: mutable view[usize]) -> i32 = TeachingInterface::sizes
export fn elisa_agent_taught_read(machine: uintptr, moves: mutable view[i64], answers: mutable view[i64]) -> i32 = TeachingInterface::read
export fn elisa_agent_taught_close(machine: uintptr) -> void = TeachingInterface::close
export fn elisa_agent_apprentice_open(rule: ElisaAgentApprenticeRule&, apprentice: mutable view[uintptr]) -> i32 = TeachingInterface::open_learner
export fn elisa_agent_apprentice_close(apprentice: uintptr) -> void = TeachingInterface::close_learner
export fn elisa_agent_apprentice_taken_over(apprentice: uintptr, seen: view[i64], actions: view[i64], played: i64, asked: u32, late: i64) -> i32 = TeachingInterface::taken_over
export fn elisa_agent_apprentice_action(apprentice: uintptr, seen: view[i64], action: mutable view[i64]) -> i32 = TeachingInterface::action
export fn elisa_agent_apprentice_machine(apprentice: uintptr, machine: mutable view[uintptr]) -> i32 = TeachingInterface::machine_of
export fn elisa_agent_apprentice_write(apprentice: uintptr, words: mutable view[i64], count: mutable view[usize]) -> i32 = TeachingInterface::write_learner
export fn elisa_agent_apprentice_read(apprentice: uintptr, words: view[i64]) -> i32 = TeachingInterface::read_learner
