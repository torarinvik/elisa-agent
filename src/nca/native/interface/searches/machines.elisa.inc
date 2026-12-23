"""
The C interface of learning a machine from sequences and their answers, and of running one (THEORY §51 and §62,
`teaching/questioning.elisa.inc` and `teaching/composing.elisa.inc`).

Symbols and answers are numbers of the caller's from 0. Sequences lie end to end in `symbols` and end at `ends`, each with
its answer. What is learned is a machine as teaching gives it: `taught_sizes`, `taught_read` and `taught_close` serve here
too. Where no machine fits or none was found within the limits, the status is 208.

`machines_question` learns by asking for the answers to sequences that it chooses, through

    int64_t ask(uintptr_t context, int64_t question, const int64_t *sequence, size_t length)

An answer below 0 ends the learning with status 202. The questions are

    0   What is the answer to this sequence? Each is asked for once.
    1   How long is the next random sequence?
    2   Which place in `alphabet` has its next symbol?
    3   What is the sum of these two answers?
    4   The random sequences begin anew. Answer 0.
    5   What changed between these two answers, the later one first? Only `machines_differences` asks this.

A machine must be right on the cases and on `checks` random sequences. `machines_changes` learns a machine of what the last
symbol of a sequence changes in the answer, as for answers that count: question 0 then asks for that change, and for the
answer itself of the empty sequence, and `unknown` is the answer where there is none. The changes along each case sum to
its answer. `machines_differences` learns the same machine from the answers: question 0 asks for these, question 5 for the
difference of two of them, or `unknown`, and the answers to the cases are not asked for.

`machines_continue` and `machines_differences` take what was learned before: `known` sequences with their answers, which
are not asked for again, and how many answers were `spent` of those that the rule allows.

`machines_compose` asks nothing. It finds a machine whose states are the answers themselves, right on every sequence paid
for and giving none that was refused its answer; it tries `budget` tables at most. Answers are here numbered from 1 to
`count`, and state 0 is the first.

`runner_open` lays out a machine to be run over symbols below `symbols`. `runner_run` writes the state after each symbol of
a sequence, and -1 from where it leaves the machine.
"""
include "../handles.elisa.inc"
include "../../teaching/questioning.elisa.inc"
include "../../teaching/running.elisa.inc"

struct ElisaAgentMachineRule layout(c):
    # The most answers asked for, the most states, and how many random sequences are tried.
    questions: i64
    states: i64
    checks: i64

struct MachineRunner:
    memory: owned region
    moves: LaidMoves @memory

module MachineInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 200
        const Stopped: i32 = 202
        const Exhausted: i32 = 208

        handler static CalledMachines(entry: void&, context: uintptr) for MachineCaller:
            def ask(question: i64, sequence: view[i64]) -> i64:
                nothing: i64 = 0
                words: i64& = &sequence[0] if sequence.len > 0 else &nothing
                entry.call_as[fn(uintptr, i64, i64&, usize) -> i64](context, question, words, sequence.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def status(reason: MachineError) -> i32:
            match reason:
                MachineError.Malformed: Malformed
                MachineError.Stopped: Stopped
                MachineError.Exhausted: Exhausted

        def questioned(rule: MachineRule&, cases: AnsweredSequences&, ask: void&, context: uintptr) -> FinishedMachine error[MachineError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            nothing: AnsweredSequences = AnsweredSequences{symbols: cases.symbols[0:0], ends: cases.ends[0:0], answers: cases.answers[0:0]}
            can MachineCaller with CalledMachines(ask, context):
                return try Questioning::learned(rule, cases, &nothing, 0)

        def changed(rule: MachineRule&, cases: AnsweredSequences&, unknown: i64, ask: void&, context: uintptr) -> FinishedMachine error[MachineError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can MachineCaller with CalledMachines(ask, context):
                return try Summing::learned(rule, cases, unknown)

        def continued(rule: MachineRule&, cases: AnsweredSequences&, known: AnsweredSequences&, spent: i64, ask: void&, context: uintptr) -> FinishedMachine error[MachineError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can MachineCaller with CalledMachines(ask, context):
                return try Questioning::learned(rule, cases, known, spent)

        def subtracted(rule: MachineRule&, cases: AnsweredSequences&, known: AnsweredSequences&, spent: i64, unknown: i64, ask: void&, context: uintptr) -> FinishedMachine error[MachineError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can MachineCaller with CalledMachines(ask, context):
                return try Summing::subtracted(rule, cases, known, spent, unknown)

        def runner_of(machine: FinishedMachine&, symbols: i64) -> MachineRunner error[MachineError] can[Memory.Allocate, Abort.Panic]:
            laid: LaidMoves = try Running::laid_out(machine.moves[:], machine.answers.count.i64(), symbols)
            region memory(4096)
            MachineRunner{memory: move memory, moves: LaidMoves{targets: laid.targets.clone(), symbols: laid.symbols, states: laid.states}}

    public:
        def question(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or machine.len != 1
            wanted: MachineRule = MachineRule{alphabet: alphabet, questions: rule.questions, states: rule.states, checks: rule.checks}
            cases: AnsweredSequences = AnsweredSequences{symbols: symbols, ends: ends, answers: answers}
            catch questioned(&wanted, &cases, (ask.cast[void&] can Unsafe.PointerCast), context):
                made: Handles::settled[FinishedMachine](move made, machine)
                error reason: status(reason)

        def changes(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], unknown: i64, ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or machine.len != 1
            wanted: MachineRule = MachineRule{alphabet: alphabet, questions: rule.questions, states: rule.states, checks: rule.checks}
            cases: AnsweredSequences = AnsweredSequences{symbols: symbols, ends: ends, answers: answers}
            catch changed(&wanted, &cases, unknown, (ask.cast[void&] can Unsafe.PointerCast), context):
                made: Handles::settled[FinishedMachine](move made, machine)
                error reason: status(reason)

        def go_on(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], known_symbols: view[i64], known_ends: view[i64], known_answers: view[i64], spent: i64, ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or machine.len != 1 or spent < 0
            wanted: MachineRule = MachineRule{alphabet: alphabet, questions: rule.questions, states: rule.states, checks: rule.checks}
            cases: AnsweredSequences = AnsweredSequences{symbols: symbols, ends: ends, answers: answers}
            known: AnsweredSequences = AnsweredSequences{symbols: known_symbols, ends: known_ends, answers: known_answers}
            catch continued(&wanted, &cases, &known, spent, (ask.cast[void&] can Unsafe.PointerCast), context):
                made: Handles::settled[FinishedMachine](move made, machine)
                error reason: status(reason)

        def differences(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], known_symbols: view[i64], known_ends: view[i64], known_answers: view[i64], spent: i64, unknown: i64, ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Shape if ask == 0 or machine.len != 1 or spent < 0
            wanted: MachineRule = MachineRule{alphabet: alphabet, questions: rule.questions, states: rule.states, checks: rule.checks}
            cases: AnsweredSequences = AnsweredSequences{symbols: symbols, ends: ends, answers: answers}
            known: AnsweredSequences = AnsweredSequences{symbols: known_symbols, ends: known_ends, answers: known_answers}
            catch subtracted(&wanted, &cases, &known, spent, unknown, (ask.cast[void&] can Unsafe.PointerCast), context):
                made: Handles::settled[FinishedMachine](move made, machine)
                error reason: status(reason)

        def compose(symbols: view[i64], ends: view[i64], answers: view[i64], refused_symbols: view[i64], refused_ends: view[i64], refused_answers: view[i64], count: i64, budget: i64, machine: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if machine.len != 1
            paid: AnsweredSequences = AnsweredSequences{symbols: symbols, ends: ends, answers: answers}
            refused: AnsweredSequences = AnsweredSequences{symbols: refused_symbols, ends: refused_ends, answers: refused_answers}
            catch Composing::composed(&paid, &refused, count, budget):
                made: Handles::settled[FinishedMachine](move made, machine)
                error reason: status(reason)

        def open_runner(machine: uintptr, symbols: i64, runner: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if machine == 0 or runner.len != 1
            catch runner_of(Handles::at[FinishedMachine](machine), symbols):
                made: Handles::settled[MachineRunner](move made, runner)
                error reason: status(reason)

        def run(runner: uintptr, sequence: view[i64], states: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if runner == 0 or states.len != sequence.len
            for at, symbol in sequence.enumerate() |states, state: i64 = 0|:
                state <- Running::after(&Handles::at[MachineRunner](runner).moves, state, symbol)
                states[at] <- state
            Success

        def close_runner(runner: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            Handles::closed[MachineRunner](runner)

export type ElisaAgentMachineRule
export fn elisa_agent_machines_question(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 = MachineInterface::question
export fn elisa_agent_machines_changes(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], unknown: i64, ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 = MachineInterface::changes
export fn elisa_agent_machines_continue(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], known_symbols: view[i64], known_ends: view[i64], known_answers: view[i64], spent: i64, ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 = MachineInterface::go_on
export fn elisa_agent_machines_differences(rule: ElisaAgentMachineRule&, alphabet: view[i64], symbols: view[i64], ends: view[i64], answers: view[i64], known_symbols: view[i64], known_ends: view[i64], known_answers: view[i64], spent: i64, unknown: i64, ask: uintptr, context: uintptr, machine: mutable view[uintptr]) -> i32 = MachineInterface::differences
export fn elisa_agent_machines_compose(symbols: view[i64], ends: view[i64], answers: view[i64], refused_symbols: view[i64], refused_ends: view[i64], refused_answers: view[i64], count: i64, budget: i64, machine: mutable view[uintptr]) -> i32 = MachineInterface::compose
export fn elisa_agent_runner_open(machine: uintptr, symbols: i64, runner: mutable view[uintptr]) -> i32 = MachineInterface::open_runner
export fn elisa_agent_runner_run(runner: uintptr, sequence: view[i64], states: mutable view[i64]) -> i32 = MachineInterface::run
export fn elisa_agent_runner_close(runner: uintptr) -> void = MachineInterface::close_runner
