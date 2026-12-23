# Whole decodes for the Python module `nca.native.decoding`: each writes its arrays where the caller asks, and raises
# `DecodingError` where it refuses.
struct ShapeTables:
    transitions: darray[darray[i64]]
    final: darray[f64]
    start: i64

struct CertifiedTerm:
    arities: darray[i64]
    risk: f64
    exact: bool
    changes: i64
    half: i64

struct BestTerm:
    log_weight: f64
    arities: darray[i64]

# How many changes from its reference a band excludes, and how often it was widened.
struct BandChanges:
    changes: i64
    rebuilds: i64

struct ChosenCandidate:
    index: i64
    count: i64
    tolerance: f64
    scores: darray[f64]

module Whole:
    private:
        def rows_of(log_weights: view[f64], alphabet: view[i64]) -> ReadRows:
            ReadRows{weights: log_weights, alphabet: alphabet}

        def written(result: Decoding?, symbols: mutable view[i64], shares: mutable view[f64]) -> f64? can[Abort.Panic]:
            found: Decoding = get result else return null
            SequenceRows::copied(found.symbols[:], symbols)
            SequenceRows::copied(found.marginals[:], shares)
            found.log_z

        def certified(result: BandAnswer?) -> CertifiedTerm?:
            found: BandAnswer = get result else return null
            CertifiedTerm{arities: found.arities, risk: found.risk, exact: found.exact, changes: found.changes, half: found.half}

        def tables(shape: OwnedAutomaton?) -> ShapeTables? can[Memory.Allocate, Abort.Panic]:
            found: OwnedAutomaton = get shape else return null
            ShapeTables{transitions: [[found.transitions[state * found.alphabet.count + column] for column in 0..<found.alphabet.count] for state in 0..<found.final.count], final: found.final, start: found.start}

        def automaton_of(alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64) -> Automaton:
            Automaton{alphabet: alphabet, transitions: transitions, weights: edges, final: final, start: start}

    public:
        # The caller has checked that the arities are distinct. They may be cut to the sequence's length.
        def terms(log_weights: view[f64], alphabet: view[i64], arities: mutable view[i64], shares: mutable view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_weights.len != arities.len * alphabet.len or shares.len != log_weights.len
            raise DecodingError.Malformed if not LogWeights::valid(log_weights)
            written(try FormatDecoder::decoded(log_weights, alphabet, arities.len.i64()), arities, shares)

        # Read the best class of the likeliest arity at each position, from what each class scores, and among classes of
        # one arity by their ranks where there are any. False where no term
        # has any weight.
        def read_terms(scores: view[f64], ranks: view[f64], class_arities: view[i64], classes: mutable view[i64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            rule: ReadingRule = try Readings::rule(class_arities, 0.0)
            try Readings::once(&rule, scores, ranks, null, classes)

        def read_weighed(scores: view[f64], ranks: view[f64], class_arities: view[i64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64, classes: mutable view[i64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            rule: ReadingRule = try Readings::rule(class_arities, 0.0)
            try Readings::once(&rule, scores, ranks, automaton_of(alphabet, transitions, edges, final, start), classes)

        # The chance that ARITIES are wrong, and each position's share of it. Null where no sequence has any weight.
        def account_terms(log_weights: view[f64], alphabet: view[i64], arities: view[i64], shares: mutable view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try Corrections::once(rows_of(log_weights, alphabet), null, arities, shares)

        def account_weighed(log_weights: view[f64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64, arities: view[i64], shares: mutable view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try Corrections::once(rows_of(log_weights, alphabet), automaton_of(alphabet, transitions, edges, final, start), arities, shares)

        def banded(log_weights: view[f64], alphabet: view[i64], slack: f64) -> CertifiedTerm? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            certified(try BandDecoder::decoded(rows_of(log_weights, alphabet), slack))

        # Arities beyond the sequence's length may all be cut to the same, but not below 3.
        def risk(log_weights: view[f64], alphabet: view[i64], selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if selected.len == 0 or not matrix_shape(log_weights.len.i64(), selected.len.i64(), alphabet.len.i64())
            raise DecodingError.Malformed if not LogWeights::valid(log_weights)
            try SequenceRisk::of_format(rows_of(log_weights, alphabet), selected)

        def weighed(log_weights: view[f64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64, symbols: mutable view[i64], shares: mutable view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if shares.len != log_weights.len or log_weights.len != symbols.len * alphabet.len
            written(try AutomatonDecoder::decoded(rows_of(log_weights, alphabet), automaton_of(alphabet, transitions, edges, final, start)), symbols, shares)

        # Whether there is a best sequence, which is then written to SYMBOLS.
        def best_weighed(log_weights: view[f64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64, symbols: mutable view[i64]) -> bool error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_weights.len != symbols.len * alphabet.len
            found: darray[i64] = get (try AutomatonDecoder::best(rows_of(log_weights, alphabet), automaton_of(alphabet, transitions, edges, final, start))) else return false
            SequenceRows::copied(found[:], symbols)
            true

        def weighed_risk(log_weights: view[f64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_weights.len != selected.len * alphabet.len
            try SequenceRisk::of_automaton(log_weights, automaton_of(alphabet, transitions, edges, final, start), selected)

        # The log weight of SELECTED and that of all other sequences.
        def partition(log_weights: view[f64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64, selected: view[i64]) -> PartitionWeights error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_weights.len != selected.len * alphabet.len
            try SequenceRisk::partition(rows_of(log_weights, alphabet), automaton_of(alphabet, transitions, edges, final, start), selected)

        def excluded(log_weights: view[f64], alphabet: view[i64], reference: view[i64], slack: f64) -> ExcludedChanges error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if alphabet.len == 0 or log_weights.len != reference.len * alphabet.len
            try BandDecoder::excluded(rows_of(log_weights, alphabet), reference, slack)

        # Both rows must hold log probabilities that sum to one, none positive where the base has none.
        def evidence(readings: view[f64], base: view[f64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Malformed if alphabet.len == 0 or not LogEvidence::matched(readings, base, alphabet.len)
            try LogEvidence::relative(rows_of(readings, alphabet), rows_of(base, alphabet), automaton_of(alphabet, transitions, edges, final, start))

        def supports(log_weights: view[f64], alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            Automata::supports(rows_of(log_weights, alphabet), automaton_of(alphabet, transitions, edges, final, start))

        def counter(length: i64) -> ShapeTables? can[Memory.Allocate, Abort.Panic]:
            tables(PriorShapes::counter(length))

        def complete(length: i64) -> ShapeTables? can[Memory.Allocate, Abort.Panic]:
            tables(PriorShapes::complete(length))

        def bounded(height: i64) -> ShapeTables? can[Memory.Allocate, Abort.Panic]:
            tables(PriorShapes::bounded(height))

        # The states from LOW to HIGH count, before each position and after the last.
        def cursor(log_weights: view[f64], alphabet: view[i64], low: view[i64], high: view[i64]) -> KeptCursor error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try KeptCursors::within(rows_of(log_weights, alphabet), low, high)

        # The log of all weight and that of the best sequence.
        def cursor_scores(cursor: mutable KeptCursor&, k: i64, log_row: view[f64]) -> BandScore error[DecodingError] can[Abort.Panic]:
            try FormatCursors::scores(&cursor.state, k, log_row)

        # Let position K read LOG_ROW from now on, without scoring it.
        def cursor_replace(cursor: mutable KeptCursor&, k: i64, log_row: view[f64]) -> void error[DecodingError] can[Abort.Panic]:
            try FormatCursors::replace(&cursor.state, k, log_row)

        def cursor_best(cursor: mutable KeptCursor&, k: i64) -> BestTerm error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            found: BestInBand = try FormatCursors::best(&cursor.state, k)
            BestTerm{log_weight: found.log_weight, arities: found.arities}

        def band(log_weights: view[f64], alphabet: view[i64], slack: f64) -> KeptBand error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try KeptBands::opened(rows_of(log_weights, alphabet), slack)

        def band_result(band: mutable KeptBand&, k: i64, log_row: view[f64]) -> CertifiedTerm? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            certified(try KeptBands::result(band, k, log_row))

        # What the certificate rests on: the changes from the reference the band excludes, and how often it widened.
        def band_changes(band: KeptBand&) -> BandChanges:
            BandChanges{changes: band.state.certificate.changes, rebuilds: band.state.certificate.rebuilds}

        # The bound on the log of all weight that the last certificate gave, or null since the rows last changed.
        def band_upper(band: KeptBand&) -> f64?:
            band.state.certificate.log_upper

        def band_row(band: KeptBand&, k: i64) -> darray[f64] error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if k < 0 or k >= FormatCursors::length(&band.state.cursor)
            [band.state.cursor.weights[k * band.state.alphabet.count.i64() + column] for column in 0..<band.state.alphabet.count.i64()]

        # A CLIP of 0 leaves the evidence as it is.
        def selection(base: view[f64], alphabet: view[i64], candidates: i64, tolerance: f64, clip: f64, alpha: f64) -> KeptSelection error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try KeptSelections::opened(base, alphabet, candidates, SelectionRule{tolerance: tolerance, clip: clip if clip != 0.0 else null, alpha: alpha})

        def selection_score(selection: mutable KeptSelection&, candidate: i64, alphabet: view[i64], transitions: view[i64], edges: view[f64], final: view[f64], start: i64) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try KeptSelections::score(selection, candidate, automaton_of(alphabet, transitions, edges, final, start))

        # Score a candidate that has no automaton for the reading's length.
        def selection_without(selection: mutable KeptSelection&, candidate: i64) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try KeptSelections::score(selection, candidate, null)

        def selection_finish(selection: mutable KeptSelection&) -> ChosenCandidate error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            found: SelectedCandidate = try EvidenceSelections::finished(&selection.state)
            ChosenCandidate{index: found.index, count: found.count, tolerance: found.tolerance, scores: selection.state.scores.clone()}
