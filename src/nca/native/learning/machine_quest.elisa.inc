"""
A finite-state machine learned from answers to chosen sequences (THEORY §51).

The learner keeps an observation table. Two prefixes whose answers differ after some suffix lie in different states, so
there are never more states than the smallest machine for the target has. It conjectures a machine and looks for a
sequence the machine gets wrong, among the labelled cases and among sequences its host draws, and adds the suffix that
shows the error.

It asks for one thing at a time and goes on when it is told: `wanted` says what. Symbols and answers are the host's
numbers, none negative. Every answer is kept, so no sequence is asked for twice.
"""
include "std:collections.elisa"
include "../planning_parts/word_table.elisa.inc"

error QuestError:
    # A limit, a symbol or an answer is not one, or the learner was told what it did not ask for.
    Setting

struct QuestRules:
    # How many symbols there are, numbered from zero and tried in turn, how many states there may be, and how many
    # while no suffix tells prefixes apart but by their own answers.
    alphabet: usize
    states: usize
    first_states: usize
    # How many drawn sequences a machine must be right on.
    checks: usize

enum QuestPhase:
    # Work out what each prefix answers after each suffix.
    Indexing
    # Find a state for every prefix with one more symbol.
    Closing
    # Compare the machine with the labelled cases, then with drawn sequences, each once its answer is known.
    Comparing
    Drawing
    Judging
    # Find the suffix that shows why the machine is wrong on a sequence.
    Splitting
    Learned
    # No machine within the limits, or the answers contradict each other.
    Refused

enum QuestWant:
    # The answer to the sequence in `word`.
    Answer
    # A sequence to compare on.
    Draw
    # Nothing more: the machine is learned, or there is none.
    Nothing

struct QuestAnswers:
    # The sequences asked for and their answers.
    words: mutable WordTable
    answers: mutable darray[i64]
    # The labelled cases, laid end to end, where each ends, and their labels.
    cases: darray[i64]
    ends: darray[i64]
    labels: darray[i64]

struct QuestTable:
    prefixes: mutable WordTable
    suffixes: mutable WordTable
    # What each prefix answers after every suffix. The number of a row is the number of its prefix and its state.
    rows: mutable WordTable
    # The state each state goes to by each symbol of the alphabet.
    targets: mutable darray[i64]

struct QuestWork:
    phase: mutable QuestPhase
    wants: mutable QuestWant
    # The sequence that waits for its answer, and the one the machine is being compared or was wrong on.
    word: mutable darray[i64]
    compared: mutable darray[i64]
    # The part of a row that is known, the prefixes still to extend, the one being extended and by which symbol.
    row: mutable darray[i64]
    pending: mutable darray[i64]
    prefix: mutable i64
    symbol: mutable usize
    checked: mutable usize

struct QuestState:
    rules: QuestRules
    known: mutable QuestAnswers
    table: mutable QuestTable
    work: mutable QuestWork

struct MachineQuest:
    memory: owned region
    state: mutable QuestState @memory

module MachineQuests:
    private:
        def refill(column: mutable darray[i64]&, values: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            column.resize(0)
            column.extend(values)

        # The answer to one sequence followed by another, or -1 where it must be asked for first. Either way
        # `work.word` holds the whole.
        def answer(state: mutable QuestState&, first: view[i64], second: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            refill(&state.work.word, first)
            state.work.word.extend(second)
            number: i64 = WordTables::find(state.known.words, state.work.word[:])
            state.known.answers[number.usize()] if number >= 0 else -1

        # Work out what a prefix answers after every suffix, as far as the answers go. Whether all is known.
        def row_known(state: mutable QuestState&, prefix: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            for place in state.work.row.count.i64()..<WordTables::count(state.table.suffixes) |state, whole: bool = true| -> whole:
                told: i64 = |state|
                    suffix: darray[i64] = WordTables::entry(state.table.suffixes, place).clone()
                    answer(state, prefix, suffix[:])
                whole <- told >= 0
                break if not whole
                state.work.row.push(told)

        def prefix_of(state: QuestState&, number: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            WordTables::entry(state.table.prefixes, number).clone()

        # Begin again with the suffixes there are.
        def reopened(state: mutable QuestState&) -> void can[Memory.Allocate, Abort.Panic]:
            state.table.rows <- WordTables::empty()
            state.work.row.resize(0)
            state.work.phase <- QuestPhase.Indexing

        # Each of these does one step of its phase. Whether it could, or waits for an answer.
        def indexed(state: mutable QuestState&) -> bool can[Memory.Allocate, Abort.Panic]:
            if WordTables::count(state.table.rows) == WordTables::count(state.table.prefixes):
                _ = |state|
                    numbers: darray[i64] = [number for number in 0.i64()..<WordTables::count(state.table.prefixes)]
                    refill(&state.work.pending, numbers[:])
                state.work.prefix <- -1
                state.work.phase <- QuestPhase.Closing
                return true
            whole: bool = |state|
                prefix: darray[i64] = prefix_of(state, WordTables::count(state.table.rows))
                row_known(state, prefix[:])
            if whole:
                WordTables::append(&state.table.rows, state.work.row[:])
                state.work.row.resize(0)
            whole

        def closed(state: mutable QuestState&) -> bool can[Memory.Allocate, Abort.Panic]:
            if state.work.prefix < 0 and state.work.pending.count == 0:
                compiled(state)
                state.work.phase <- QuestPhase.Comparing
                return true
            if state.work.prefix < 0:
                state.work.prefix <- state.work.pending[state.work.pending.count - 1]
                state.work.pending.resize(state.work.pending.count - 1)
                state.work.symbol <- 0
            extended(state)

        # Extend the prefix by the symbol, and keep the sequence as a prefix where it needs a state of its own.
        def extended(state: mutable QuestState&) -> bool can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                longer: darray[i64] = [...prefix_of(state, state.work.prefix), state.work.symbol.i64()]
                return false if not row_known(state, longer[:])
                if WordTables::find(state.table.rows, state.work.row[:]) < 0:
                    if WordTables::count(state.table.prefixes).usize() >= limit(state):
                        state.work.phase <- QuestPhase.Refused
                        return true
                    state.work.pending.push(WordTables::count(state.table.prefixes))
                    WordTables::append(&state.table.rows, state.work.row[:])
                    WordTables::append(&state.table.prefixes, longer[:])
            state.work.row.resize(0)
            state.work.symbol <- state.work.symbol + 1
            state.work.prefix <- -1 if state.work.symbol == state.rules.alphabet else state.work.prefix
            true

        def limit(state: QuestState&) -> usize:
            min(state.rules.states, state.rules.first_states) if WordTables::count(state.table.suffixes) == 1 else state.rules.states

        # The machine the closed table says: the state of each prefix with one more symbol.
        def compiled(state: mutable QuestState&) -> void can[Memory.Allocate, Abort.Panic]:
            state.table.targets.resize(0)
            for prefix in 0.i64()..<WordTables::count(state.table.prefixes) |state|:
                for symbol in 0..<state.rules.alphabet |state|:
                    state.table.targets.push(state_of(state, prefix, symbol))
                    state.work.row.resize(0)

        # The state of a prefix with one more symbol. Its row was worked out when the table was closed.
        def state_of(state: mutable QuestState&, prefix: i64, symbol: usize) -> i64 can[Memory.Allocate, Abort.Panic]:
            longer: darray[i64] = [...prefix_of(state, prefix), symbol.i64()]
            WordTables::find(state.table.rows, state.work.row[:]) if row_known(state, longer[:]) else -1

        # The state the machine is in after a sequence, and what it answers there.
        def state_after(state: QuestState&, word: view[i64]) -> i64 can[Abort.Panic]:
            (state.table.targets[at.usize() * state.rules.alphabet + symbol.usize()] for symbol in word with at: i64 = 0)

        def said(state: QuestState&, word: view[i64]) -> i64 can[Abort.Panic]:
            WordTables::entry(state.table.rows, state_after(state, word))[0]

        def case_at[@held](state: QuestState& @held, place: usize) -> view[i64] @held can[Abort.Panic]:
            state.known.cases[(state.known.ends[place - 1].usize() if place > 0 else 0):state.known.ends[place].usize()]

        def compared(state: mutable QuestState&) -> bool can[Memory.Allocate, Abort.Panic]:
            for place in 0..<state.known.labels.count |state|:
                continue if said(state, case_at(state, place)) == state.known.labels[place]
                refill(&state.work.compared, case_at(state, place))
                state.work.phase <- QuestPhase.Splitting
                return true
            state.work.checked <- 0
            state.work.phase <- QuestPhase.Drawing
            true

        def drew(state: mutable QuestState&) -> bool:
            state.work.phase <- QuestPhase.Learned if state.work.checked >= state.rules.checks else QuestPhase.Drawing
            state.work.checked >= state.rules.checks

        def judged(state: mutable QuestState&) -> bool can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                told: i64 = replaced(state, 0)
                return false if told < 0
                state.work.phase <- QuestPhase.Drawing if said(state, state.work.compared[:]) == told else QuestPhase.Splitting
            state.work.checked <- state.work.checked + 1
            true

        # What is answered where the machine's state after `cut` symbols takes their place, or -1 where that must be
        # asked for first.
        def replaced(state: mutable QuestState&, cut: usize) -> i64 can[Memory.Allocate, Abort.Panic]:
            prefix: darray[i64] = prefix_of(state, state_after(state, state.work.compared[:cut]))
            rest: darray[i64] = state.work.compared[cut:].clone()
            answer(state, prefix[:], rest[:])

        # Two neighbouring cuts whose answers differ show a suffix that tells two prefixes of one state apart.
        def split(state: mutable QuestState&) -> bool can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                first: i64 = replaced(state, 0)
                return false if first < 0
                for cut in 1..<state.work.compared.count + 1 |state, previous: i64 = first|:
                    told: i64 = replaced(state, cut)
                    return false if told < 0
                    return told_apart(state, cut) if told != previous
                    previous <- told
            state.work.phase <- QuestPhase.Refused
            true

        # Begin again with one more suffix, unless there is that one already.
        def told_apart(state: mutable QuestState&, cut: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            if WordTables::find(state.table.suffixes, state.work.compared[cut:]) >= 0:
                state.work.phase <- QuestPhase.Refused
            else:
                WordTables::append(&state.table.suffixes, state.work.compared[cut:])
                reopened(state)
            true

        def stepped(state: mutable QuestState&) -> bool can[Memory.Allocate, Abort.Panic]:
            match state.work.phase:
                QuestPhase.Indexing: indexed(state)
                QuestPhase.Closing: closed(state)
                QuestPhase.Comparing: compared(state)
                QuestPhase.Drawing: drew(state)
                QuestPhase.Judging: judged(state)
                QuestPhase.Splitting: split(state)
                QuestPhase.Learned: false
                QuestPhase.Refused: false

        def wanted_in(phase: QuestPhase) -> QuestWant:
            match phase:
                QuestPhase.Learned: QuestWant.Nothing
                QuestPhase.Refused: QuestWant.Nothing
                QuestPhase.Drawing: QuestWant.Draw
                _: QuestWant.Answer

        # Go on until something is wanted.
        def advanced(state: mutable QuestState&) -> void can[Memory.Allocate, Abort.Panic]:
            while stepped(state) |state|:
                pass
            state.work.wants <- wanted_in(state.work.phase)

        def begun(rules: QuestRules, cases: view[i64], ends: view[i64], labels: view[i64]) -> MachineQuest can[Memory.Allocate, Abort.Panic]:
            region memory(65536)
            MachineQuest{
                memory: move memory,
                state: QuestState{
                    rules: rules,
                    known: QuestAnswers{words: WordTables::empty(), answers: [], cases: cases.clone(), ends: ends.clone(), labels: labels.clone()},
                    table: QuestTable{prefixes: WordTables::empty(), suffixes: WordTables::empty(), rows: WordTables::empty(), targets: []},
                    work: QuestWork{phase: QuestPhase.Indexing, wants: QuestWant.Nothing, word: [], compared: [], row: [], pending: [], prefix: -1, symbol: 0, checked: 0}
                }
            }

        def read_by(word: view[i64], alphabet: usize) -> bool:
            all symbol in word where symbol >= 0 and symbol.usize() < alphabet

    public:
        # A learner with labelled cases laid end to end in `cases`, each ending at its place in `ends`.
        def opened(rules: QuestRules, cases: view[i64], ends: view[i64], labels: view[i64]) -> MachineQuest error[QuestError] can[Memory.Allocate, Abort.Panic]:
            raise QuestError.Setting if:
                rules.alphabet == 0 or rules.states == 0 or rules.first_states == 0 or ends.len != labels.len
                not read_by(cases, rules.alphabet) or any label in labels where label < 0
                (ends[ends.len - 1] if ends.len > 0 else 0) != cases.len.i64()
                any place in 0..<ends.len where ends[place] < (ends[place - 1] if place > 0 else 0)
            learner: mutable MachineQuest = begun(rules, cases, ends, labels)
            # The empty sequence is the first prefix and the first suffix.
            WordTables::append(&learner.state.table.prefixes, cases[:0])
            WordTables::append(&learner.state.table.suffixes, cases[:0])
            advanced(&learner.state)
            move learner

        def wants(state: QuestState&) -> QuestWant:
            state.work.wants

        # The sequence whose answer is wanted.
        def word[@held](state: QuestState& @held) -> view[i64] @held:
            state.work.word[:]

        # Take the answer that was wanted.
        def told(state: mutable QuestState&, reply: i64) -> void error[QuestError] can[Memory.Allocate, Abort.Panic]:
            raise QuestError.Setting if reply < 0 or state.work.wants is not QuestWant.Answer
            WordTables::append(&state.known.words, state.work.word[:])
            state.known.answers.push(reply)
            advanced(state)

        # Take the sequence that was wanted to compare on.
        def drawn(state: mutable QuestState&, word: view[i64]) -> void error[QuestError] can[Memory.Allocate, Abort.Panic]:
            raise QuestError.Setting if not read_by(word, state.rules.alphabet) or state.work.wants is not QuestWant.Draw
            refill(&state.work.compared, word)
            state.work.phase <- QuestPhase.Judging
            advanced(state)

        # What each state of the learned machine answers, or nothing where none was learned.
        def outputs(state: QuestState&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if state.work.phase is not QuestPhase.Learned
            [WordTables::entry(state.table.rows, number)[0] for number in 0.i64()..<WordTables::count(state.table.rows)]

        # The state each of them goes to by each symbol.
        def targets(state: QuestState&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            state.table.targets.clone()
