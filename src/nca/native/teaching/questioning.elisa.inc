"""
Learning a machine from answers to sequences that the learner chooses (THEORY §51).

The learner keeps prefixes and suffixes. Prefixes whose answers differ after some suffix lie in different states
(NCA.distinguished_prefixes_need_states), so it never builds more states than the smallest machine has. Where the machine
is wrong on a sequence, a suffix of that sequence exposes the error and is kept.

Where the answers themselves have no finite machine, as those of a counter, the change that one more symbol makes may
have one (NCA.counter_differences_follow_control), and the answer is the sum of the changes (NCA.differences_rebuild).
"""
include "./composing.elisa.inc"

const enum MachineQuestion of i64:
    # The answer to a sequence.
    Answer = 0
    # The length of the next random sequence, and the place in the alphabet of its next symbol.
    Length = 1
    Symbol = 2
    # The sum of two answers, whose numbers are the sequence.
    Sum = 3
    # The random sequences begin anew. The answer has no meaning.
    Begin = 4

effect MachineCaller:
    def ask(question: i64, sequence: view[i64]) -> i64

struct MachineRule:
    # The symbols, numbered from 0. One may be named more than once and is then drawn more often.
    alphabet: view[i64]
    # The most answers asked for, the most states, and how many random sequences a machine must be right on.
    questions: i64
    states: i64
    checks: i64

# The sequences asked about: a tree with a node for each and its answer or -1.
struct AskedSequences:
    after: mutable NumberMap
    answers: mutable darray[i64]
    asked: mutable i64
    # The sequence to ask about.
    sequence: mutable darray[i64]

struct MachineLearning:
    asked: mutable AskedSequences
    # The sequences that the machine must be right on, and their answers.
    cases: mutable NumberRows
    case_answers: mutable darray[i64]
    prefixes: mutable NumberRows
    suffixes: mutable NumberRows
    # Rows of the answers after each suffix, as a tree, how many nodes it has, and the state that each row is.
    rows: mutable NumberMap
    row_nodes: mutable i64
    states: mutable NumberMap
    # Prefixes whose next states are to be found.
    waiting: mutable darray[i64]
    # The state after each symbol in each state, a row a state, and the answers of the states.
    moves: mutable darray[i64]
    answers: mutable darray[i64]
    # The sequence that the machine was last wrong on.
    wrong: mutable darray[i64]

module Questioning:
    public:
        def opened() -> MachineLearning can[Memory.Allocate, Abort.Panic]:
            learning: mutable MachineLearning = MachineLearning{asked: AskedSequences{after: NumberMaps::empty(), answers: [-1], asked: 0, sequence: []}, cases: Rows::empty(), case_answers: [], prefixes: Rows::empty(), suffixes: Rows::empty(), rows: NumberMaps::empty(), row_nodes: 1, states: NumberMaps::empty(), waiting: [], moves: [], answers: [], wrong: []}
            _ = |learning|
                restart(&learning)
            learning

        # Forgets the machine and keeps the answers.
        def restart(learning: mutable MachineLearning&) -> void can[Memory.Allocate, Abort.Panic]:
            learning.waiting.resize(0)
            Rows::clear(&learning.prefixes)
            Rows::clear(&learning.suffixes)
            Rows::add(&learning.prefixes, learning.waiting[:])
            Rows::add(&learning.suffixes, learning.waiting[:])
            NumberMaps::clear(&learning.rows)
            NumberMaps::clear(&learning.states)
            learning.row_nodes <- 1

        def told(question: MachineQuestion, sequence: view[i64], most: i64) -> i64 error[MachineError] can[MachineCaller, Abort.Panic]:
            answer: i64 = MachineCaller.ask(question.i64(), sequence)
            raise MachineError.Stopped if answer < 0 or answer >= most
            answer

        # The node after a symbol, which is `fresh` where there was none.
        def grown(after: mutable NumberMap&, node: i64, symbol: i64, fresh: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            known: i64 = NumberMaps::found(after, HistoryTrees::key(node, symbol), fresh)
            NumberMaps::put(after, HistoryTrees::key(node, symbol), fresh) if known == fresh
            known

        # The node of the sequence to ask about.
        def node_of(asked: mutable AskedSequences&) -> i64 can[Memory.Allocate, Abort.Panic]:
            for at in 0..<asked.sequence.count |asked, node: i64 = 0| -> node:
                node <- grown(&asked.after, node, asked.sequence[at], asked.answers.count.i64())
                asked.answers.push(-1) if node == asked.answers.count.i64()

        # The answer to the sequence to ask about, which is asked for once.
        def answered(asked: mutable AskedSequences&, questions: i64) -> i64 error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            node: i64 = node_of(asked)
            if asked.answers[node] < 0:
                raise MachineError.Exhausted if asked.asked >= questions
                asked.answers[node] <- try told(MachineQuestion.Answer, asked.sequence[:], HistoryTrees::Symbols)
                asked.asked <- asked.asked + 1
            asked.answers[node]

        def set_sequence(learning: mutable MachineLearning&, prefix: i64, symbol: i64, suffix: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            learning.asked.sequence.resize(0)
            learning.asked.sequence.extend(Rows::row(&learning.prefixes, prefix))
            learning.asked.sequence.push(symbol) if symbol >= 0
            learning.asked.sequence.extend(suffix)

        # The node of the row of answers of a prefix, or of one with one more symbol, after each suffix.
        def row_node(learning: mutable MachineLearning&, prefix: i64, symbol: i64, questions: i64) -> i64 error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            for suffix in 0..<learning.suffixes.ends.count.i64() |learning, node: i64 = 0| -> node:
                set_sequence(learning, prefix, symbol, Rows::row(&learning.suffixes, suffix))
                node <- grown(&learning.rows, node, (try answered(&learning.asked, questions)), learning.row_nodes)
                learning.row_nodes <- learning.row_nodes + 1 if node == learning.row_nodes else learning.row_nodes

        # The state of a row of answers, or -1.
        def state_at(learning: MachineLearning&, node: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&learning.states, node, -1)

        # Finds the state after each symbol in each state, and adds those that are new.
        def close(learning: mutable MachineLearning&, rule: MachineRule&, most: i64) -> void error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            learning.waiting.resize(0)
            for state in 0..<learning.prefixes.ends.count.i64() |learning|:
                NumberMaps::put(&learning.states, (try row_node(learning, state, -1, rule.questions)), state)
                learning.waiting.push(state)
            while learning.waiting.count > 0 |learning|:
                prefix: i64 = learning.waiting[learning.waiting.count - 1]
                learning.waiting.resize(learning.waiting.count - 1)
                for symbol in rule.alphabet |learning|:
                    try add_after(learning, prefix, symbol, rule, most)

        # Makes what follows a prefix a state if no state has its row.
        def add_after(learning: mutable MachineLearning&, prefix: i64, symbol: i64, rule: MachineRule&, most: i64) -> void error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            _ = |learning|
                node: i64 = try row_node(learning, prefix, symbol, rule.questions)
                return if state_at(learning, node) >= 0
                raise MachineError.Exhausted if learning.prefixes.ends.count.i64() >= most
                NumberMaps::put(&learning.states, node, learning.prefixes.ends.count.i64())
            learning.waiting.push(learning.prefixes.ends.count.i64())
            set_sequence(learning, prefix, symbol, rule.alphabet[0:0])
            Rows::add(&learning.prefixes, learning.asked.sequence[:])

        # Writes the machine that the rows tell.
        def conjecture(learning: mutable MachineLearning&, rule: MachineRule&) -> void error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            learning.moves.resize(0)
            learning.answers.resize(0)
            for state in 0..<learning.prefixes.ends.count.i64() |learning|:
                for symbol in rule.alphabet |learning|:
                    learning.moves.push(state_at(learning, try row_node(learning, state, symbol, rule.questions)))
            for state in 0..<learning.prefixes.ends.count.i64() |learning|:
                set_sequence(learning, state, -1, rule.alphabet[0:0])
                learning.answers.push(try answered(&learning.asked, rule.questions))

        # The state after a sequence, or -1 where a symbol is not of the alphabet.
        def reached(learning: MachineLearning&, rule: MachineRule&, sequence: view[i64]) -> i64 can[Abort.Panic]:
            for symbol in sequence |state: i64 = 0| -> state:
                place: i64 = place_of(rule.alphabet, symbol)
                return -1 if place < 0
                state <- learning.moves[state * rule.alphabet.len.i64() + place]

        def place_of(alphabet: view[i64], symbol: i64) -> i64 can[Abort.Panic]:
            for place, one in alphabet.enumerate():
                return place.i64() if one == symbol
            -1

        # Whether a state has this answer, or there is none for the sequence.
        def agrees(learning: MachineLearning&, state: i64, answer: i64) -> bool can[Abort.Panic]:
            state < 0 or learning.answers[state] == answer

        # Finds a sequence that the machine answers wrongly, among the cases and then among random ones, and leaves it as the
        # sequence asked about.
        def find_wrong(learning: mutable MachineLearning&, rule: MachineRule&) -> bool error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            for case in 0..<learning.cases.ends.count.i64() |learning|:
                continue if agrees(learning, reached(learning, rule, Rows::row(&learning.cases, case)), learning.case_answers[case])
                learning.asked.sequence.resize(0)
                learning.asked.sequence.extend(Rows::row(&learning.cases, case))
                return true
            for _ in 0..<rule.checks |learning| -> false:
                try draw(&learning.asked, rule.alphabet)
                state: i64 = reached(learning, rule, learning.asked.sequence[:])
                return true if (try answered(&learning.asked, rule.questions)) != learning.answers[state]

        def draw(asked: mutable AskedSequences&, alphabet: view[i64]) -> void error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            asked.sequence.resize(0)
            for _ in 0..<(try told(MachineQuestion.Length, asked.sequence[:], HistoryTrees::Symbols)) |asked|:
                asked.sequence.push(alphabet[try told(MachineQuestion.Symbol, alphabet[0:0], alphabet.len.i64())])

        # Keeps the suffix of a sequence answered wrongly after which the machine takes two states for one.
        def expose(learning: mutable MachineLearning&, rule: MachineRule&) -> void error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            learning.wrong.resize(0)
            learning.wrong.extend(learning.asked.sequence[:])
            _ = |learning|
                before: i64 = try answered(&learning.asked, rule.questions)
                for cut in 1..<learning.wrong.count + 1 |learning|:
                    set_sequence(learning, reached(learning, rule, learning.wrong[:cut]), -1, learning.wrong[cut:])
                    continue if (try answered(&learning.asked, rule.questions)) == before
                    raise MachineError.Exhausted if any suffix in 0..<learning.suffixes.ends.count.i64() where same(Rows::row(&learning.suffixes, suffix), learning.wrong[cut:])
                    Rows::add(&learning.suffixes, learning.wrong[cut:])
                    return
            raise MachineError.Exhausted

        def same(one: view[i64], other: view[i64]) -> bool can[Abort.Panic]:
            one.len == other.len and all at in 0..<one.len where one[at] == other[at]

        # How many answers the cases have, equal ones counted once.
        def answers_met(answers: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            met: mutable NumberMap = NumberMaps::empty()
            for answer in answers |met|:
                NumberMaps::put(&met, answer, 1)
            met.used.i64()

        # Learns a machine that is right on the cases and on random sequences. The first states are found with no suffix:
        # they are answers, and more of them than the cases have, and one, mark a target that no machine has.
        def search(learning: mutable MachineLearning&, rule: MachineRule&) -> void error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            first: i64 = answers_met(learning.case_answers[:]) + 1
            while true |learning|:
                try close(learning, rule, first if learning.suffixes.ends.count == 1 and first < rule.states else rule.states)
                try conjecture(learning, rule)
                return if not try find_wrong(learning, rule)
                try expose(learning, rule)

        def finished(learning: MachineLearning&, alphabet: view[i64]) -> FinishedMachine can[Memory.Allocate, Abort.Panic]:
            moves: darray[i64] =
                for at, target in learning.moves.enumerate() |moves: darray[i64] = []| -> moves:
                    moves.extend([(at / alphabet.len).i64(), alphabet[at % alphabet.len], target])
            region memory(4096)
            FinishedMachine{memory: move memory, moves: moves.clone(), answers: learning.answers.clone()}

        def checked(rule: MachineRule&, cases: AnsweredSequences&, known: AnsweredSequences&) -> void error[MachineError] can[Abort.Panic]:
            raise MachineError.Malformed if rule.alphabet.len == 0 or rule.questions < 1 or rule.states < 1 or not Sequences::fit(cases) or not Sequences::fit(known)
            raise MachineError.Malformed if any symbol in rule.alphabet where symbol < 0 or symbol >= HistoryTrees::Symbols
            raise MachineError.Malformed if any answer in cases.answers where answer < 0
            raise MachineError.Malformed if any answer in known.answers where answer < 0

        # Learns a machine that is right on the cases. `known` are sequences answered before, and `spent` answers count as
        # asked for.
        def learned(rule: MachineRule&, cases: AnsweredSequences&, known: AnsweredSequences&, spent: i64) -> FinishedMachine error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            try checked(rule, cases, known)
            learning: mutable MachineLearning = opened()
            _ = |learning|
                learning.asked.asked <- spent
                for number in 0..<Sequences::count(known) |learning|:
                    continue if any symbol in Sequences::symbols(known, number) where symbol < 0
                    learning.asked.sequence.resize(0)
                    learning.asked.sequence.extend(Sequences::symbols(known, number))
                    learning.asked.answers[node_of(&learning.asked)] <- known.answers[number]
                for case in 0..<Sequences::count(cases) |learning|:
                    Rows::add(&learning.cases, Sequences::symbols(cases, case))
                    learning.case_answers.push(cases.answers[case])
                try search(&learning, rule)
            finished(&learning, rule.alphabet)

module Summing:
    private:
        # Adds a sequence as a case, with what its last symbol changed in the answer, unless its node is among those held.
        def add_case(learning: mutable MachineLearning&, held: mutable NumberMap&, sequence: view[i64], questions: i64) -> void error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            learning.asked.sequence.resize(0)
            learning.asked.sequence.extend(sequence)
            _ = |learning, held|
                node: i64 = Questioning::node_of(&learning.asked)
                return if NumberMaps::holds(held, node)
                NumberMaps::put(held, node, 1)
            learning.case_answers.push(try Questioning::answered(&learning.asked, questions))
            Rows::add(&learning.cases, sequence)

        # The sum of the changes along a sequence, or -1 where one is not known.
        def total(learning: MachineLearning&, rule: MachineRule&, sequence: view[i64], unknown: i64) -> i64 error[MachineError] can[MachineCaller, Abort.Panic]:
            return -1 if learning.answers[0] == unknown
            for at in 0..<sequence.len |sum: i64 = learning.answers[0]| -> sum:
                state: i64 = Questioning::reached(learning, rule, sequence[:at + 1])
                return -1 if state < 0 or learning.answers[state] == unknown
                sum <-
                    both: i64[2] = [sum, learning.answers[state]]
                    try Questioning::told(MachineQuestion.Sum, both[:], HistoryTrees::Symbols)

        # The first sequence whose sum is not its answer, or -1.
        def missed(learning: MachineLearning&, rule: MachineRule&, sums: AnsweredSequences&, unknown: i64) -> i64 error[MachineError] can[MachineCaller, Abort.Panic]:
            for number in 0..<Sequences::count(sums):
                return number if (try total(learning, rule, Sequences::symbols(sums, number), unknown)) != sums.answers[number]
            -1

        # Adds the prefixes of a sequence that are no cases yet, and says how many they are.
        def add_prefixes(learning: mutable MachineLearning&, held: mutable NumberMap&, sequence: view[i64], questions: i64) -> i64 error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            before: i64 = learning.case_answers.count.i64()
            for length in 0..<sequence.len + 1 |learning, held|:
                try add_case(learning, held, sequence[:length], questions)
            learning.case_answers.count.i64() - before

        # Learns a machine from the cases, and says how many prefixes of the first sequence whose sum is wrong it added to
        # them, or -1 where all sums are right.
        def mended(learning: mutable MachineLearning&, held: mutable NumberMap&, rule: MachineRule&, sums: AnsweredSequences&, unknown: i64) -> i64 error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            _ = try Questioning::told(MachineQuestion.Begin, rule.alphabet[0:0], HistoryTrees::Symbols)
            try Questioning::search(learning, rule)
            wrong: i64 = try missed(learning, rule, sums, unknown)
            return -1 if wrong < 0
            try add_prefixes(learning, held, Sequences::symbols(sums, wrong), rule.questions)

    public:
        # Learns a machine of the changes that one more symbol makes, whose sum along each sequence is its answer. The change
        # of a sequence is what is asked for, `unknown` where there is none, and that of the empty one is its answer. The
        # prefixes of a sequence whose sum is wrong become cases, until all are right.
        def learned(rule: MachineRule&, sums: AnsweredSequences&, unknown: i64) -> FinishedMachine error[MachineError] can[MachineCaller, Memory.Allocate, Abort.Panic]:
            try Questioning::checked(rule, sums, sums)
            learning: mutable MachineLearning = Questioning::opened()
            raise MachineError.Exhausted if (try Questioning::answered(&learning.asked, rule.questions)) == unknown
            _ = |learning|
                held: mutable NumberMap = NumberMaps::empty()
                for number in 0..<Sequences::count(sums) |learning, held|:
                    try add_case(&learning, &held, Sequences::symbols(sums, number), rule.questions)
                while added >= 0 |learning, held, added: i64 = 1|:
                    raise MachineError.Exhausted if added == 0
                    Questioning::restart(&learning)
                    added <- try mended(&learning, &held, rule, sums, unknown)
            Questioning::finished(&learning, rule.alphabet)
