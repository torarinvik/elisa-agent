"""
Evaluating what is read as a term in prefix order, and accounting for the risk of the value (THEORY §18-22, §27).

Each position reads a class, and a class has an arity. The host knows what a class means, how sure each reading is, and which
positions an answer rests on. It is asked for no more than the account needs.
"""

# What a reading is asked to decide.
enum TermDecision:
    # Which class it is.
    Class
    # Which arity its class has.
    Arity
    # Which class it is among those of one arity, given by its place among the distinct arities.
    Among(place: i64)

# What is gained from a format that shows when a single arity is wrong (THEORY §19).
const enum TermDetection of i64:
    Unused = 0
    # Half the risk of each arity.
    Markov = 1
    # The smaller of that and what two failures cost together, which takes that no failure makes another likelier.
    Pairs = 2

struct EvaluationRule:
    # Whether the likeliest arities that form a term are read, or each position alone.
    corrected: bool
    detection: TermDetection
    # Whether an answer may rest on some positions alone. All count otherwise, and the host is not asked.
    selective: bool

error TermHostError:
    # The host could not answer.
    Failed

effect TermHost:
    # A number, at least 0, that differs once the chances of a position's classes do, or -1 where that is not known.
    def version(position: i64) -> i64 error[TermHostError]
    # Writes the log of the chance of each distinct arity, the least first.
    def log_chances(position: i64, row: mutable view[f64]) -> void error[TermHostError]
    # The chance that the reading decides wrongly.
    def risk(position: i64, decision: TermDecision) -> f64 error[TermHostError]
    # Marks the positions that the value of these classes rests on, where one that counts costs its weight and any other what
    # it costs to be left out.
    def rests_on(classes: view[i64], weights: view[f64], left_out: view[f64], marks: mutable view[bool]) -> void error[TermHostError]

effect TermMeaning:
    # The value of a position from those of its children, which come before it.
    def value(position: i64, class_number: i64, children: view[i64]) -> void error[TermHostError]

# What one solve keeps, so that a changed position costs little. Nothing of it decides an account's total.
struct TermEvaluation:
    rule: EvaluationRule
    reader: mutable TermReader
    correction: mutable TermCorrection
    # The version, the log chances and the risks among each arity of every position, the risks NaN until they are asked for.
    versions: mutable darray[i64]
    log_rows: mutable darray[f64]
    risks: mutable darray[f64]

# The classes that were read, and their arities.
struct ReadTerm:
    classes: darray[i64]
    arities: darray[i64]

module TermEvaluations:
    private:
        const Unasked: f64 = 0.0 / 0.0

        def width_of(state: TermEvaluation&) -> i64:
            state.reader.rule.order.count.i64()

        def place_of(state: TermEvaluation&, arity: i64) -> i64 can[Abort.Panic]:
            Readings::place_in(state.reader.rule.order[:], arity)

        def alone(state: TermEvaluation&, scores: view[f64]) -> darray[i64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if any score in scores where score != score
            Decisions::row_argmax(scores, state.reader.rule.class_arities.count.i64())

        # The risks of one decision at every position.
        def risks_of(count: usize, decision: TermDecision) -> darray[f64] error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            for position in 0..<count.i64() |risks: darray[f64] = []| -> risks:
                risks.push(try TermHost.risk(position, decision))

        # The risks among the arities that were read.
        def risks_among(state: TermEvaluation&, term: ReadTerm&) -> darray[f64] error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            for position, arity in term.arities.enumerate() |risks: darray[f64] = []| -> risks:
                risks.push(try TermHost.risk(position.i64(), TermDecision.Among(place_of(state, arity))))

        def marks(state: TermEvaluation&, term: ReadTerm&, weights: view[f64], left_out: view[f64]) -> darray[bool] error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            marks: mutable darray[bool] = [not state.rule.selective for _ in weights]
            if state.rule.selective:
                try TermHost.rests_on(term.classes[:], weights, left_out, marks[:])
            marks

        # Shares of the arities' risk, with the risk among one arity added where the value rests on the class.
        def with_risks(state: TermEvaluation&, term: ReadTerm&, shares: view[f64], among: view[f64], charges: mutable view[f64]) -> void error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            counted: darray[f64] =
                marked: darray[bool] =
                    nothing: darray[f64] = [0.0 for _ in among]
                    try marks(state, term, among, nothing[:])
                [risk if marked[position] else 0.0 for position, risk in among.enumerate()]
            charges[0:shares.len] <- [RoundedSums::upper_add(share, counted_value)
                                      for share, counted_value in shares.zip(counted[0:shares.len])]

        def detected(detection: TermDetection, arities: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            markov: darray[f64] = RoundedSums::markov_shares(arities)
            match detection:
                TermDetection.Pairs:
                    pairs: darray[f64] = RoundedSums::pair_shares(arities)
                    pairs if RoundedSums::upper_sum(pairs[:]) < RoundedSums::upper_sum(markov[:]) else markov
                _: markov

        # The account of positions that were read alone.
        def charge_alone(state: TermEvaluation&, term: ReadTerm&, charges: mutable view[f64]) -> void error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            arities: darray[f64] = try risks_of(term.arities.count, TermDecision.Arity)
            if state.rule.detection is TermDetection.Unused:
                classes: darray[f64] = try risks_of(term.arities.count, TermDecision.Class)
                marked: darray[bool] = try marks(state, term, classes[:], arities[:])
                charges[0:classes.len] <-
                    [risk if marked[position] else arities[position] for position, risk in classes.enumerate()]
            else:
                shares: darray[f64] = detected(state.rule.detection, arities[:])
                among: darray[f64] = try risks_among(state, term)
                try with_risks(state, term, shares[:], among[:], charges)

        def cleared[T](values: mutable view[T], value: T) -> void can[Abort.Panic]:
            values[:] <- [value for _ in values]

        # Asks for the chances of the positions whose version is another than before.
        def refresh(state: mutable TermEvaluation&, count: usize) -> void error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            if state.versions.count != count:
                state.versions.resize(count)
                state.log_rows.resize(count * state.reader.rule.order.count)
                state.risks.resize(count * state.reader.rule.order.count)
                cleared(state.versions[:], -1)
            for position in 0..<count.i64() |state|:
                version: i64 = try TermHost.version(position)
                continue if version >= 0 and version == state.versions[position]
                # A host that fails now is asked again.
                state.versions[position] <- -1
                try TermHost.log_chances(position, state.log_rows[position * width_of(state):(position + 1) * width_of(state)])
                cleared(state.risks[position * width_of(state):(position + 1) * width_of(state)], Unasked)
                state.versions[position] <- version

        # As `risks_among`, asking for each once.
        def risks_kept(state: mutable TermEvaluation&, term: ReadTerm&) -> darray[f64] error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            for position, arity in term.arities.enumerate() |state, risks: darray[f64] = []| -> risks:
                risks.push(try risk_kept(state, position.i64(), place_of(state, arity)))

        def risk_kept(state: mutable TermEvaluation&, position: i64, place: i64) -> f64 error[TermHostError] can[TermHost, Abort.Panic]:
            cell: i64 = position * width_of(state) + place
            if state.risks[cell] != state.risks[cell]:
                state.risks[cell] <- try TermHost.risk(position, TermDecision.Among(place))
            state.risks[cell]

        # The account of arities that were decoded together (THEORY §21.5). False where nothing has any weight.
        def charge_corrected(state: mutable TermEvaluation&, term: ReadTerm&, charges: mutable view[f64]) -> bool error[DecodingError, TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            try refresh(state, term.arities.count)
            shares: mutable darray[f64] = [0.0 for _ in charges]
            _ = |state, shares|
                _: f64 = get (try Corrections::account(&state.correction, state.log_rows[:], term.arities[:], shares[:])) else return false
            among: darray[f64] = try risks_kept(state, term)
            try with_risks(state, term, shares[:], among[:], charges)
            true

    public:
        def opened(rule: EvaluationRule, reader: TermReader, correction: TermCorrection) -> TermEvaluation can[Memory.Allocate]:
            TermEvaluation{rule: rule, reader: reader, correction: correction, versions: [], log_rows: [], risks: []}

        # What the scores say, and by the ranks where there are any, as `Readings::read` does it.
        def read(state: mutable TermEvaluation&, scores: view[f64], ranks: view[f64]) -> ReadTerm error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if scores.len == 0 or scores.len % state.reader.rule.class_arities.count != 0 or not Readings::ranked(ranks, scores)
            classes: mutable darray[i64] = [0 for _ in 0..<scores.len / state.reader.rule.class_arities.count] if state.rule.corrected else try alone(state, ranks if ranks.len > 0 else scores)
            _ = |state, classes|
                _: bool = try Readings::read(&state.reader, scores, ranks, classes[:]) if state.rule.corrected else false
            ReadTerm{classes: classes, arities: [state.reader.rule.class_arities[class_number] for class_number in classes]}

        # What each position is charged of the chance that the value is wrong. False where the classes form no term, or none has
        # any weight.
        def account(state: mutable TermEvaluation&, scores: view[f64], ranks: view[f64], charges: mutable view[f64]) -> bool error[DecodingError, TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if charges.len * state.reader.rule.class_arities.count != scores.len
            term: ReadTerm = try read(state, scores, ranks)
            return false if not PrefixTerms::valid(term.arities[:])
            return try charge_corrected(state, &term, charges) if state.rule.corrected
            try charge_alone(state, &term, charges)
            true

        # The least that the account can still come to while the readings at these positions stay as they are (THEORY §22).
        # Positions that are decoded together may yet change each other, so there it is nothing.
        def floor(state: TermEvaluation&, fixed: view[i64]) -> f64 error[TermHostError] can[TermHost, Memory.Allocate, Abort.Panic]:
            return 0.0 if state.rule.corrected
            if state.rule.detection is TermDetection.Unused:
                for position in fixed |total: f64 = 0.0| -> total:
                    risk: f64 = try TermHost.risk(position, TermDecision.Class)
                    # Either may be the smaller where they were calibrated apart.
                    arity: f64 = (try TermHost.risk(position, TermDecision.Arity)) if state.rule.selective else risk
                    total <- RoundedSums::lower_add(total, arity if arity < risk else risk)
            else:
                floors: darray[f64] =
                    risks: darray[f64] =
                        for position in fixed |risks: darray[f64] = []| -> risks:
                            risks.push(try TermHost.risk(position, TermDecision.Arity))
                    RoundedSums::detection_floors(risks[:])
                floors[1] if state.rule.detection is TermDetection.Pairs and floors[1] < floors[0] else floors[0]

        # Values every position of the term that is read, children first and the whole last. False where the classes form no
        # term, or one that the automaton does not accept.
        def valued(state: mutable TermEvaluation&, scores: view[f64], ranks: view[f64]) -> bool error[DecodingError, TermHostError] can[TermMeaning, Memory.Allocate, Abort.Panic]:
            _ = |state|
                term: ReadTerm = try read(state, scores, ranks)
                return false if not PrefixTerms::valid(term.arities[:]) or not accepted(state, term.arities[:])
                try walk(&term)
            true

        # The next account takes nothing over from the ones before: the chances come from elsewhere now, or the risks alone.
        def forget(state: mutable TermEvaluation&, chances: bool) -> void can[Abort.Panic]:
            if chances:
                cleared(state.versions[:], -1)
            cleared(state.risks[:], Unasked)

    private:
        def walk(term: ReadTerm&) -> void error[TermHostError] can[TermMeaning, Memory.Allocate, Abort.Panic]:
            tree: darray[i64] = PrefixTerms::children(term.arities[:])
            for before in 0..<term.classes.count.i64():
                position: i64 = term.classes.count.i64() - 1 - before
                try TermMeaning.value(position, term.classes[position], tree[children_from(term, tree[position]):children_from(term, tree[position + 1])])

        def children_from(term: ReadTerm&, offset: i64) -> i64:
            term.classes.count.i64() + 1 + offset

        def accepted(state: TermEvaluation&, arities: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            return true if state.reader.automata.count == 0
            finite(Automata::log_weight(PriorShapes::automaton(&state.reader.automata[0]), arities))

struct KeptEvaluation:
    memory: owned region
    state: mutable TermEvaluation @memory

extend KeptReaders:
    public:
        # An evaluation of classes with these arities, with a slack or an automaton as a reader has them.
        def evaluation(class_arities: view[i64], slack: f64, automaton: Automaton?, rule: EvaluationRule) -> KeptEvaluation error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            state: TermEvaluation =
                reader: TermReader = try Readings::opened(try Readings::rule(class_arities, slack), try listed(automaton))
                correction: TermCorrection = try Corrections::opened(reader.rule.order[:], slack, try listed(automaton))
                TermEvaluations::opened(rule, reader, correction)
            KeptEvaluation{memory: move memory, state: state}
