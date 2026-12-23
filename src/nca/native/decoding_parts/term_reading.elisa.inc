# Reading symbols as a prefix term (THEORY §21-23, §27). Each position has a score for every class. A class has an arity,
# and an arity weighs what its classes score together. The likeliest sequence of arities that forms a term, or that an
# automaton accepts, decides the arities. Each position then reads the best class of its arity: the one that scores most,
# or where the caller ranks the classes apart from their scores, the one of the highest rank.
struct ReadingRule:
    class_arities: darray[i64]
    # Each class's place in `order`, the distinct arities from the least to the largest.
    class_groups: darray[i64]
    order: darray[i64]
    # How far a band may miss, or 0 for none.
    slack: f64

# What a reader keeps of the scores it read last. A cursor, a band or an automaton is one element or none.
struct TermReader:
    rule: ReadingRule
    automata: darray[OwnedAutomaton]
    scores: mutable darray[f64]
    cursors: mutable darray[CursorState]
    bands: mutable darray[CertifiedCursor]
    # The arities decided last, empty where nothing could be decided.
    arities: mutable darray[i64]

module Readings:
    private:
        def width_of(rule: ReadingRule&) -> i64:
            rule.class_arities.count.i64()

        def grouped(rule: ReadingRule&, scores: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            Decisions::grouped_masses(scores, rule.class_groups[:], rule.order.count.i64())

        # The log weights of the arities at each position.
        def weighed(rule: ReadingRule&, scores: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            masses: darray[f64] = grouped(rule, scores)
            [log(mass) for mass in masses]

        # The same as shares of each position, or empty where a position has no weight.
        def shared(rule: ReadingRule&, scores: view[f64]) -> darray[f64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            masses: darray[f64] = grouped(rule, scores)
            raise DecodingError.Malformed if any mass in masses where not (mass >= 0.0) or not finite(mass)
            totals: darray[f64] = [total_of(masses[k * rule.order.count:(k + 1) * rule.order.count]) for k in 0..<(masses.count / rule.order.count)]
            return [] if any total in totals where not (total > 0.0)
            [log(mass / totals[place / rule.order.count]) for place, mass in masses.enumerate()]

        def total_of(row: view[f64]) -> f64 can[Abort.Panic]:
            for mass in row |total: f64 = 0.0| -> total:
                total += mass

        def row_of(state: TermReader&, scores: view[f64], k: i64) -> view[f64]:
            scores[k * width_of(&state.rule):(k + 1) * width_of(&state.rule)]

        def changed(state: TermReader&, scores: view[f64], k: i64) -> bool can[Abort.Panic]:
            any column, score in row_of(state, scores, k).enumerate() where score != state.scores[k * width_of(&state.rule) + column.i64()]

        # Weigh the positions whose scores changed, and decide the arities anew where any did.
        def followed(state: mutable TermReader&, scores: view[f64]) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            anchor, moved =
                for k in 0..<(scores.len.i64() / width_of(&state.rule)) |state, anchor: i64 = 0, moved: bool = false| -> (anchor, moved):
                    continue if not changed(state, scores, k)
                    region row_scope:
                        row: darray[f64] = weighed(&state.rule, row_of(state, scores, k))
                        try FormatCursors::replace(&state.cursors[0], k, row[:])
                    anchor, moved <- (k, true)
            return if not moved and state.arities.count > 0
            state.arities <- try decided(state, anchor)

        def supported(state: mutable TermReader&, anchor: i64) -> bool error[DecodingError] can[Abort.Panic]:
            score: BandScore = try FormatCursors::current(&state.cursors[0], anchor)
            finite(score.log_z)

        def decided(state: mutable TermReader&, anchor: i64) -> darray[i64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            return [] if not try supported(state, anchor)
            best: BestInBand = try FormatCursors::best(&state.cursors[0], anchor)
            best.arities

        # As `followed`, in a band that vouches for its answer.
        def followed_banded(state: mutable TermReader&, scores: view[f64]) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            for k in 0..<(scores.len.i64() / width_of(&state.rule)) |state|:
                if changed(state, scores, k):
                    state.arities <- try climbed(state, scores, k)
                    # Without weight at a position the band is lost, and the next reading begins anew.
                    return if state.bands.count == 0

        def climbed(state: mutable TermReader&, scores: view[f64], k: i64) -> darray[i64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            row: darray[f64] = try shared(&state.rule, row_of(state, scores, k))
            if row.count == 0:
                state.bands <- []
                return []
            named(try BandCursors::climb(&state.bands[0], k, row[:]))

        # Each position's best class of its arity, or without arities its best class of all. Whether there were arities.
        def choose(rule: ReadingRule&, ranks: view[f64], arities: view[i64], classes: mutable view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            chosen: darray[i64] = Decisions::row_argmax(ranks, width_of(rule)) if arities.len == 0 else Decisions::grouped_argmax(ranks, rule.class_arities[:], arities)
            SequenceRows::copied(chosen[:], classes)
            arities.len > 0

        # The likeliest sequence among terms, or among what the automaton accepts. Empty for none.
        def likeliest(rows: ReadRows, automaton: Automaton?) -> darray[i64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            accepting: Automaton = get automaton else return symbols_of(try FormatDecoder::decoded(rows.weights, rows.alphabet, SequenceRows::length(rows)))
            raise DecodingError.Malformed if not equal(accepting.alphabet, rows.alphabet)
            try best_accepted(rows, accepting)

        def symbols_of(found: Decoding?) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            decoding: Decoding = get found else return []
            decoding.symbols

        def named(found: BandAnswer?) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            answer: BandAnswer = get found else return []
            answer.arities

        # Keep nothing that the next reading could build on.
        def forget(state: mutable TermReader&) -> void can[Memory.Allocate, Abort.Panic]:
            state.cursors <- []
            state.bands <- []
            state.arities <- []

        def refused(state: mutable TermReader&, reason: DecodingError) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            forget(state)
            raise reason

        def begin(state: mutable TermReader&, scores: view[f64]) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            forget(state)
            if state.rule.slack > 0.0:
                try begin_banded(state, scores)
            else:
                state.cursors <- [try cursor_of(state, scores)]
                state.arities <- try decided(state, 0)

        def cursor_of(state: TermReader&, scores: view[f64]) -> CursorState error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] = weighed(&state.rule, scores)
            try KeptCursors::whole(ReadRows{weights: weights[:], alphabet: state.rule.order[:]})

        def begin_banded(state: mutable TermReader&, scores: view[f64]) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            state.bands <- |state|
                weights: darray[f64] = try shared(&state.rule, scores)
                return if weights.count == 0
                [try BandCursors::opened(ReadRows{weights: weights[:], alphabet: state.rule.order[:]}, state.rule.slack)]
            state.arities <- named(try BandCursors::result(&state.bands[0], 0))

        def accepted(state: TermReader&, scores: view[f64]) -> darray[i64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            weights: darray[f64] = weighed(&state.rule, scores)
            try best_accepted(ReadRows{weights: weights[:], alphabet: state.rule.order[:]}, PriorShapes::automaton(&state.automata[0]))

        # The likeliest sequence the automaton accepts, or empty for none.
        def best_accepted(rows: ReadRows, automaton: Automaton) -> darray[i64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try AutomatonDecoder::check(rows, automaton)
            best: darray[i64] = get (try AutomatonDecoder::best(rows, automaton)) else return []
            best

        # Decide the arities for these scores. Whether there are any.
        def attended(state: mutable TermReader&, scores: view[f64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if state.automata.count > 0:
                state.arities <- try accepted(state, scores)
            elif not kept(state, scores):
                try begin(state, scores)
            elif state.rule.slack > 0.0:
                try followed_banded(state, scores)
            else:
                try followed(state, scores)
            state.scores <- scores.clone()
            state.arities.count > 0

        def kept(state: TermReader&, scores: view[f64]) -> bool:
            state.scores.count == scores.len and (state.cursors.count > 0 or state.bands.count > 0)

    public:
        # The rule for classes of these arities.
        def rule(class_arities: view[i64], slack: f64) -> ReadingRule error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if class_arities.len == 0 or any arity in class_arities where arity < 0
            raise DecodingError.Malformed if not (slack >= 0.0 and slack < 1.0)
            order: darray[i64] =
                sorted: darray[i64] = RaggedCursor::ascending(class_arities)
                [class_arities[column] for place, column in sorted.enumerate() if place == 0 or class_arities[sorted[place - 1]] != class_arities[column]]
            ReadingRule{class_arities: class_arities.clone(), class_groups: [place_in(order[:], arity) for arity in class_arities], order: order, slack: slack}

        def equal(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and all place, value in left.enumerate() where value == right[place]

        # Where an arity stands in the order, or -1.
        def place_in(order: view[i64], arity: i64) -> i64 can[Abort.Panic]:
            for place, value in order.enumerate():
                return place.i64() if value == arity
            -1

        # A reader for terms, or with an automaton over the rule's arities for the sequences that one accepts.
        def opened(rule: ReadingRule, automata: darray[OwnedAutomaton]) -> TermReader error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if automata.count > 0 and (rule.slack > 0.0 or not equal(automata[0].alphabet[:], rule.order[:]))
            TermReader{rule: rule, automata: automata, scores: [], cursors: [], bands: [], arities: []}

        # Whether RANKS are fit to rank the classes that SCORES weigh. Empty ranks leave that to the scores.
        def ranked(ranks: view[f64], scores: view[f64]) -> bool:
            ranks.len == 0 or ranks.len == scores.len

        # Read the scores once, keeping nothing. Whether the classes form a term, as `read` answers it.
        def once(rule: ReadingRule&, scores: view[f64], ranks: view[f64], automaton: Automaton?, classes: mutable view[i64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if classes.len == 0 or scores.len != classes.len * rule.class_arities.count or not ranked(ranks, scores)
            arities: darray[i64] =
                weights: darray[f64] = weighed(rule, scores)
                raise DecodingError.Malformed if not LogWeights::valid(weights[:])
                try likeliest(ReadRows{weights: weights[:], alphabet: rule.order[:]}, automaton)
            choose(rule, ranks if ranks.len > 0 else scores, arities[:], classes)

        # Read each position's class into CLASSES. Whether they form a term: where none has any weight, each position
        # reads its best class alone.
        def read(state: mutable TermReader&, scores: view[f64], ranks: view[f64], classes: mutable view[i64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if classes.len == 0 or scores.len != classes.len * state.rule.class_arities.count or not ranked(ranks, scores)
            # Scores that are refused may have changed some rows already.
            _: bool = catch (attended(state, scores)):
                found: found
                error reason: try refused(state, reason)
            choose(&state.rule, ranks if ranks.len > 0 else scores, state.arities[:], classes)
