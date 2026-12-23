# What a caller keeps between calls, each with the memory it grows in. A function that may let one grow takes the whole
# kept value, whose memory the new arrays then belong to, and not its state alone.
struct KeptCursor:
    memory: owned region
    state: mutable CursorState @memory

struct KeptBand:
    memory: owned region
    state: mutable CertifiedCursor @memory

struct KeptPartition:
    memory: owned region
    state: mutable PartitionCursor @memory

struct KeptSelection:
    memory: owned region
    state: mutable EvidenceSelection @memory

module KeptCursors:
    private:
        # The largest arity. One longer than the sequence can take part in no term, and is cut to the first such.
        def reach_of(rows: ReadRows) -> i64 can[Abort.Panic]:
            most: i64 = Rows::length(rows) + 1
            (reach if arity <= reach else (arity if arity <= most else most) for arity in rows.alphabet with reach: i64 = 0)

        def limits_of(rows: ReadRows, centre: view[i64], half: i64) -> BandLimits error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if centre.len == 0:
                middle: darray[i64] = [0 for _ in 0..<(Rows::length(rows) + 1)]
                return BandShapes::limits(middle[:], middle.count.i64(), reach_of(rows))
            raise DecodingError.Shape if centre.len.i64() != Rows::length(rows) + 1
            raise DecodingError.Malformed if half < 0 or half > BandShapes::Widest or any value in centre where value < -BandShapes::Widest or value > BandShapes::Widest
            BandShapes::limits(centre, half, reach_of(rows))

        def checked(rows: ReadRows) -> void error[DecodingError] can[Abort.Panic]:
            raise DecodingError.Shape if rows.alphabet.len == 0 or rows.weights.len == 0 or rows.weights.len % rows.alphabet.len != 0
            raise DecodingError.Malformed if any arity in rows.alphabet where arity < 0
            raise DecodingError.Malformed if not LogWeights::valid(rows.weights)

    public:
        # A cursor in the band within HALF of CENTRE, one value before each position and after the last, or without
        # a centre in no band at all.
        def opened(rows: ReadRows, centre: view[i64], half: i64) -> KeptCursor error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try checked(rows)
            region memory(4096)
            KeptCursor{memory: move memory, state: try FormatCursors::opened(rows, try limits_of(rows, centre, half))}

        # A cursor over the states from LOW to HIGH before each position and after the last. A row whose HIGH is below
        # its LOW has none.
        def within(rows: ReadRows, low: view[i64], high: view[i64]) -> KeptCursor error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if rows.alphabet.len == 0 or low.len == 0 or rows.weights.len != (low.len - 1) * rows.alphabet.len or high.len != low.len
            raise DecodingError.Malformed if not LogWeights::valid(rows.weights) or any arity in rows.alphabet where arity < 0
            raise DecodingError.Malformed if any k, state in low.enumerate() where state < 0 or high[k] >= (low.len - k).i64() or high[k] < -1
            region memory(4096)
            KeptCursor{memory: move memory, state: try FormatCursors::opened(rows, BandLimits{low: low.clone(), high: high.clone()})}

module KeptBands:
    public:
        def opened(rows: ReadRows, slack: f64) -> KeptBand error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptBand{memory: move memory, state: try BandCursors::opened(rows, slack)}

        # The best of all sequences, after giving position K the row LOG_ROW where that is not empty.
        def result(kept: mutable KeptBand&, k: i64, log_row: view[f64]) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if log_row.len == 0:
                try BandCursors::result(&kept.state, k)
            else:
                try BandCursors::climb(&kept.state, k, log_row)

        # A bound on the log of all weight, after giving position K the row LOG_ROW where that is not empty.
        def bound(kept: mutable KeptBand&, k: i64, log_row: view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if log_row.len == 0:
                try BandCursors::normalizer(&kept.state, k)
            else:
                try BandCursors::climb_normalizer(&kept.state, k, log_row)

        def risk(kept: KeptBand&, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try BandCursors::sequence_risk(&kept.state, selected)

module KeptPartitions:
    public:
        # The caller has checked the automaton.
        def opened(automaton: Automaton) -> KeptPartition can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptPartition{memory: move memory, state: PartitionCursors::opened(automaton)}

        def weights(kept: mutable KeptPartition&, log_weights: view[f64], selected: view[i64]) -> PartitionWeights error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try PartitionCursors::partition(&kept.state, log_weights, selected)

module KeptSelections:
    public:
        def opened(base: view[f64], alphabet: view[i64], candidates: i64, rule: SelectionRule) -> KeptSelection error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptSelection{memory: move memory, state: try EvidenceSelections::opened(base, alphabet, candidates, rule)}

        def observe(kept: mutable KeptSelection&, reading: view[f64]) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try EvidenceSelections::observe(&kept.state, reading)

        def score(kept: mutable KeptSelection&, candidate: i64, automaton: Automaton?) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try EvidenceSelections::score(&kept.state, candidate, automaton)

        # Score the candidates from FIRST on, up to the first whose automaton for this length was not yet given. How
        # many of all were scored.
        def advance(kept: mutable KeptSelection&, first: i64) -> i64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try EvidenceSelections::advance(&kept.state, first)
