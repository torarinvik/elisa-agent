# A cursor in a band around the sequence that was likeliest first, with a bound on what lies outside (THEORY
# §23.3-23.4). The band widens where the bound asks for it, and never narrows.
struct CertifiedCursor:
    cursor: mutable CursorState
    # The arities as they were given, and the reference sequence's classes.
    alphabet: darray[i64]
    reference: darray[i64]
    shape: BandShape
    slack: f64
    # The mass off the reference, in blocks of so many rows.
    blocks: mutable darray[f64]
    block_size: i64
    certificate: mutable BandCertificate

struct BandCertificate:
    mass: TailMass
    # The band holds every sequence with fewer changes than this.
    changes: i64
    rebuilds: i64
    # A bound on the log of all weight, or null since the rows last changed.
    log_upper: f64?

module BandCursors:
    private:
        def rows_of(state: CertifiedCursor&) -> ReadRows:
            ReadRows{weights: state.cursor.weights[:], alphabet: state.alphabet[:]}

        def half_of(state: CertifiedCursor&) -> i64:
            state.shape.reach * (state.certificate.changes - 1)

        def widen(state: mutable CertifiedCursor&) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            state.certificate <- BandCertificate{mass: state.certificate.mass, changes: state.certificate.changes + 1, rebuilds: state.certificate.rebuilds + 1, log_upper: null}
            try FormatCursors::rebanded(&state.cursor, BandShapes::limits(state.shape.centre[:], half_of(state), state.shape.reach))

        # Whether SCORE bounds all weight closely enough against LOG_TAIL, and where MAXIMUM asks for it, whether no
        # sequence outside can weigh more than the best inside.
        def settles(state: CertifiedCursor&, score: BandScore, log_tail: f64, maximum: bool) -> bool:
            finite(score.log_z) and log_tail <= log(state.slack) + score.log_z and (not maximum or score.log_x >= log_tail)

        # Bound all weight, widening the band until that settles it. The best weight inside, or null where nothing has
        # any.
        def certified(state: mutable CertifiedCursor&, k: i64, first: BandScore, maximum: bool) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<(FormatCursors::length(&state.cursor) + 2) |state, score: BandScore = first|:
                region bound:
                    log_tail: f64 = try BandDecoder::tail_weight(state.certificate.mass, &state.shape, state.certificate.changes, FormatCursors::length(&state.cursor))
                    if settles(state, score, log_tail, maximum):
                        state.certificate <- BandCertificate{mass: state.certificate.mass, changes: state.certificate.changes, rebuilds: state.certificate.rebuilds, log_upper: LogWeights::add(score.log_z, log_tail)}
                        return score.log_x
                    return null if log_tail == UNREACHABLE
                try widen(state)
                score <- try FormatCursors::current(&state.cursor, k)
            null

        def answered(state: mutable CertifiedCursor&, k: i64, score: BandScore) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            risk, best = |state|
                log_x: f64 = get (try certified(state, k, score, true)) else return null
                best: BestInBand = try FormatCursors::best(&state.cursor, k)
                log_upper: f64 = get state.certificate.log_upper else raise DecodingError.Uncertified
                (try BandDecoder::settled_risk(rows_of(state), best.arities[:], log_x, log_upper), best)
            BandAnswer{arities: best.arities, risk: risk, exact: true, changes: state.certificate.changes, half: half_of(state)}

        def bounded(state: mutable CertifiedCursor&, k: i64, score: BandScore) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            _: f64 = get (try certified(state, k, score, false)) else return null
            state.certificate.log_upper

        # The mass off the reference after row K has changed. A band that holds everything has no tail to sum.
        def refreshed(state: mutable CertifiedCursor&, k: i64) -> TailMass error[DecodingError] can[Abort.Panic]:
            return state.certificate.mass if half_of(state) >= state.shape.cover or state.certificate.changes > FormatCursors::length(&state.cursor)
            get FormatTail::block_summary(state.cursor.weights[:], state.reference[:], state.blocks[:], state.block_size, k) else raise DecodingError.Shape

        # Let position K read LOG_ROW from now on. The band and its reference stay.
        def replaced(state: mutable CertifiedCursor&, k: i64, log_row: view[f64]) -> BandScore error[DecodingError] can[Abort.Panic]:
            raise DecodingError.Shape if log_row.len != state.alphabet.count or k < 0 or k >= FormatCursors::length(&state.cursor)
            raise DecodingError.Malformed if not BandShapes::probable_row(log_row)
            score: BandScore = try FormatCursors::climb(&state.cursor, k, log_row)
            state.certificate <- BandCertificate{mass: try refreshed(state, k), changes: state.certificate.changes, rebuilds: state.certificate.rebuilds, log_upper: null}
            score

    public:
        # Rows must hold log probabilities whose sum is at most one, over distinct arities.
        def opened(rows: ReadRows, slack: f64) -> CertifiedCursor error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if rows.alphabet.len == 0 or rows.weights.len == 0 or rows.weights.len % rows.alphabet.len != 0
            raise DecodingError.Malformed if not (slack > 0.0 and slack < 1.0) or not SelectionColumns::distinct(rows.alphabet) or any arity in rows.alphabet where arity < 0 or arity > BandShapes::LargestArity
            raise DecodingError.Malformed if not BandShapes::probable(rows)
            reference: darray[i64] = BandShapes::reference(rows)
            shape: BandShape = BandShapes::around(rows, reference[:])
            block_size: i64 = FormatTail::block_size(SequenceRows::length(rows), SequenceRows::width(rows))
            blocks: mutable darray[f64] = [0.0 for _ in 0..<(2 * FormatTail::blocks_for(SequenceRows::length(rows), block_size))]
            mass: TailMass = get FormatTail::block_summary(rows.weights, reference[:], blocks[:], block_size, -1) else raise DecodingError.Shape
            changes: i64 = FormatTail::initial_changes(mass, log(slack), SequenceRows::length(rows))
            raise DecodingError.Overflow if changes < 0
            cursor: CursorState = try FormatCursors::opened(rows, BandShapes::limits(shape.centre[:], shape.reach * (changes - 1), shape.reach))
            CertifiedCursor{cursor: cursor, alphabet: rows.alphabet.clone(), reference: reference, shape: shape, slack: slack, blocks: blocks, block_size: block_size, certificate: BandCertificate{mass: mass, changes: changes, rebuilds: 0, log_upper: null}}

        # The best of all sequences and its risk, or null where none has any weight.
        def result(state: mutable CertifiedCursor&, k: i64) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try answered(state, k, try FormatCursors::current(&state.cursor, k))

        # A bound on the log of all weight, or null where there is none.
        def normalizer(state: mutable CertifiedCursor&, k: i64) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try bounded(state, k, try FormatCursors::current(&state.cursor, k))

        # Replace one row, and answer as `result` or `normalizer` do.
        def climb(state: mutable CertifiedCursor&, k: i64, log_row: view[f64]) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try answered(state, k, try replaced(state, k, log_row))

        def climb_normalizer(state: mutable CertifiedCursor&, k: i64, log_row: view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try bounded(state, k, try replaced(state, k, log_row))

        # A bound on the risk of any prefix term, also outside the band (THEORY §23.3). Needs a certificate for the
        # rows as they are.
        def sequence_risk(state: CertifiedCursor&, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            weight: f64 = get SelectedSequence::accepted(state.cursor.weights[:], state.alphabet[:], selected) else raise DecodingError.Rejected
            raise DecodingError.Weight if weight != weight or weight == -UNREACHABLE
            log_upper: f64 = get state.certificate.log_upper else raise DecodingError.Uncertified
            try BandDecoder::settled_risk(rows_of(state), selected, weight, log_upper)
