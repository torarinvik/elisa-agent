"""
The C interface of machines whose parts are amended (THEORY §52.13, `teaching/amending.elisa.inc`).

`amending_open` keeps machines and the episodes they were shown, each numbered from 0; none ever changes. The caller answers
`int64_t ask(void *context, int64_t question, int64_t number, const int64_t *history, size_t count)` as for teaching
(`teaching.elisa.inc`), and its helpers answer question 2. Each is asked once about a history in weighing.

`amending_show` keeps an episode: the observations and the right action after each, or -1 where it is not judged.
`amending_merge` makes a machine from episodes. Each of its helpers is one of the caller's by its number or -1 - m for the
machine m, which is then its part. `amending_amend` gives the machine shown one more episode: at each judged step where it
delegates to a part that gives another action, the part is shown that action as well if the whole has fewer states then.
`amending_teach` lets a machine act through the caller's episodes and amends it after each takeover, until `clean` episodes
in a row needed none or a limit is reached. `counts` receives the clean episodes at the end, the takeovers, the actions
demonstrated and the episodes.

`amending_choice` says what a machine holds after a history: an action, 0 for none, or -1 - h for what its helper h
answers. `amending_read` copies its moves, three numbers each, its answers and its helpers. `sizes` has four numbers: how
many each of these takes, and the states of the machine with those of its parts. Where there is no room it answers 87.
"""
include "../handles.elisa.inc"
include "../../teaching/amending.elisa.inc"

struct ElisaAgentAmendingRule layout(c):
    clean: i64
    episodes: i64
    takeovers: i64

module AmendingInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200
        const Stopped: i32 = 202

        def called(entry: void&, context: uintptr, question: i64, number: i64, history: view[i64]) -> i64 can[Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            nothing: i64 = 0
            words: i64& = &history[0] if history.len > 0 else &nothing
            entry.call_as[fn(uintptr, i64, i64, i64&, usize) -> i64](context, question, number, words, history.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        handler static CalledHelpers(entry: void&, context: uintptr) for AmendingCaller:
            def help(helper: i64, history: view[i64]) -> i64:
                called(entry, context, TeachingQuestion.Help.i64(), helper, history) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def says(machines: uintptr, helper: i64, history: view[i64], entry: void&, context: uintptr) -> i64 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can AmendingCaller with CalledHelpers(entry, context):
                return catch Amending::says(Handles::at[AmendedMachines](machines), helper, history):
                    answer: answer
                    error _: TeachingAnswers::Stopped

        handler static CalledLearner(machines: uintptr, entry: void&, context: uintptr) for TeachingCaller:
            def ask(question: i64, number: i64, history: view[i64]) -> i64:
                if question == TeachingQuestion.Help.i64():
                    says(machines, number, history, entry, context) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                else:
                    called(entry, context, question, (Amending::taken((Handles::at[AmendedMachines](machines) can Unsafe.PointerCast), number) if question == TeachingQuestion.Act.i64() else number), history) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def status(reason: TeachingError) -> i32:
            match reason:
                TeachingError.Malformed: Malformed
                TeachingError.Stopped: Stopped

        def merged(machines: uintptr, episodes: view[i64], helpers: view[i64], entry: void&, context: uintptr) -> i64 error[TeachingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can AmendingCaller with CalledHelpers(entry, context):
                return try Amending::add_machine(Handles::at[AmendedMachines](machines), episodes, helpers)

        def amended(machines: uintptr, machine: i64, episode: i64, entry: void&, context: uintptr) -> i64 error[TeachingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can AmendingCaller with CalledHelpers(entry, context):
                return try Amending::amended(Handles::at[AmendedMachines](machines), machine, episode)

        def taught(machines: uintptr, teaching: mutable Teaching&, machine: i64, rule: AmendingRule, entry: void&, context: uintptr) -> TeachingCounts error[TeachingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can AmendingCaller with CalledHelpers(entry, context):
                can TeachingCaller with CalledLearner(machines, entry, context):
                    return try Amending::teach(Handles::at[AmendedMachines](machines), teaching, machine, rule)

        def known(machines: uintptr, machine: i64) -> bool can[Unsafe.PointerCast]:
            machine >= 0 and machine < Handles::at[AmendedMachines](machines).shown.count.i64()

        def settle(number: i64, output: mutable view[i64]) -> i32 can[Abort.Panic]:
            output[0] <- number
            Success

        def copy_row(row: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            for place, number in row.enumerate() |output|:
                output[place] <- number

    public:
        def open(machines: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if machines.len != 1
            Handles::settled[AmendedMachines](Amending::opened(), machines)

        def close(machines: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[AmendedMachines](machines)

        def show(machines: uintptr, seen: view[i64], right: view[i64], episode: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if machines == 0 or episode.len != 1
            catch Amending::add_episode(Handles::at[AmendedMachines](machines), seen, right):
                number: settle(number, episode)
                error reason: status(reason)

        def merge(machines: uintptr, episodes: view[i64], helpers: view[i64], ask: uintptr, context: uintptr, machine: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if machines == 0 or ask == 0 or machine.len != 1
            catch merged(machines, episodes, helpers, (ask.cast[void&] can Unsafe.PointerCast), context):
                number: settle(number, machine)
                error reason: status(reason)

        def amend(machines: uintptr, machine: i64, episode: i64, ask: uintptr, context: uintptr, more: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if machines == 0 or ask == 0 or more.len != 1
            return Malformed if not known(machines, machine) or episode < 0 or episode >= Handles::at[AmendedMachines](machines).episodes.seen.ends.count.i64()
            catch amended(machines, machine, episode, (ask.cast[void&] can Unsafe.PointerCast), context):
                number: settle(number, more)
                error reason: status(reason)

        def teach(machines: uintptr, machine: i64, rule: ElisaAgentAmendingRule&, ask: uintptr, context: uintptr, more: mutable view[i64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if machines == 0 or ask == 0 or more.len != 1 or counts.len != 4
            _ = |counts|
                teaching: mutable Teaching = Lessons::opened()
                wanted: AmendingRule = AmendingRule{clean: rule.clean, episodes: rule.episodes, takeovers: rule.takeovers}
                catch taught(machines, &teaching, machine, wanted, (ask.cast[void&] can Unsafe.PointerCast), context):
                    told: copy_row([told.run, told.takeovers, told.demonstrated, told.episodes][:], counts)
                    error reason: return status(reason)
            settle(Handles::at[AmendedMachines](machines).learner, more)

        def choice(machines: uintptr, machine: i64, history: view[i64]) -> i64 can[Abort.Panic, Unsafe.PointerCast]:
            return 0 if machines == 0 or not known(machines, machine)
            Amending::choice(Handles::at[AmendedMachines](machines), machine, history)

        def read(machines: uintptr, machine: i64, moves: mutable view[i64], answers: mutable view[i64], helpers: mutable view[i64], sizes: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            return Shape if machines == 0 or sizes.len != 4
            return Malformed if not known(machines, machine)
            kept: AmendedMachines& = Handles::at[AmendedMachines](machines)
            copy_row([Rows::size(&kept.moves, machine), Rows::size(&kept.answers, machine), Rows::size(&kept.helpers, machine), kept.states[machine]][:], sizes)
            return Small if sizes[0] > moves.len.i64() or sizes[1] > answers.len.i64() or sizes[2] > helpers.len.i64()
            copy_row(Rows::row(&kept.moves, machine), moves)
            copy_row(Rows::row(&kept.answers, machine), answers)
            copy_row(Rows::row(&kept.helpers, machine), helpers)
            Success

export fn elisa_agent_amending_open(machines: mutable view[uintptr]) -> i32 = AmendingInterface::open
export fn elisa_agent_amending_close(machines: uintptr) -> void = AmendingInterface::close
export fn elisa_agent_amending_show(machines: uintptr, seen: view[i64], right: view[i64], episode: mutable view[i64]) -> i32 = AmendingInterface::show
export fn elisa_agent_amending_merge(machines: uintptr, episodes: view[i64], helpers: view[i64], ask: uintptr, context: uintptr, machine: mutable view[i64]) -> i32 = AmendingInterface::merge
export fn elisa_agent_amending_amend(machines: uintptr, machine: i64, episode: i64, ask: uintptr, context: uintptr, more: mutable view[i64]) -> i32 = AmendingInterface::amend
export fn elisa_agent_amending_teach(machines: uintptr, machine: i64, rule: ElisaAgentAmendingRule&, ask: uintptr, context: uintptr, more: mutable view[i64], counts: mutable view[i64]) -> i32 = AmendingInterface::teach
export fn elisa_agent_amending_choice(machines: uintptr, machine: i64, history: view[i64]) -> i64 = AmendingInterface::choice
export fn elisa_agent_amending_read(machines: uintptr, machine: i64, moves: mutable view[i64], answers: mutable view[i64], helpers: mutable view[i64], sizes: mutable view[i64]) -> i32 = AmendingInterface::read
