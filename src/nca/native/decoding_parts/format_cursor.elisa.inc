# Decoding kept around a place, so that a change of one position's weights is rescored from the sums on either side of
# it (THEORY §23.4, Theorems 23.7-23.10). The rows before position `ahead` and after `behind` are current.
struct CursorState:
    # The log weights, a row of them for each position, over arities no longer than the sequence.
    weights: mutable darray[f64]
    alphabet: darray[i64]
    # The classes from the least arity to the largest.
    order: darray[i64]
    band: mutable CursorBand
    place: mutable CursorPlace

# Which states the band admits, and the sums and best weights of the ways to and from each.
struct CursorBand:
    limits: BandLimits
    offsets: darray[i64]
    before_sums: mutable darray[f64]
    before_maxima: mutable darray[f64]
    after_sums: mutable darray[f64]
    after_maxima: mutable darray[f64]

struct CursorPlace:
    ahead: i64
    behind: i64
    # How many positions were summed anew.
    swept: i64

module FormatCursors:
    private:
        def rows_of(state: CursorState&) -> ReadRows:
            ReadRows{weights: state.weights[:], alphabet: state.alphabet[:]}

        def ragged(state: CursorState&) -> RaggedRows:
            RaggedRows{low: state.band.limits.low[:], high: state.band.limits.high[:], offsets: state.band.offsets[:]}

        def before(state: CursorState&) -> CursorRows:
            CursorRows{sums: state.band.before_sums[:], maxima: state.band.before_maxima[:]}

        def after(state: CursorState&) -> CursorRows:
            CursorRows{sums: state.band.after_sums[:], maxima: state.band.after_maxima[:]}

        # Bring the rows up to position K, and those from BEHIND on, up to date.
        def settle(state: mutable CursorState&, k: i64, behind: i64) -> void error[DecodingError] can[Abort.Panic]:
            if state.place.ahead < k:
                raise DecodingError.Overflow if not RaggedCursor::advance(state.band.before_sums[:], state.band.before_maxima[:], rows_of(state), ragged(state), state.place.ahead, k)
                state.place <- CursorPlace{ahead: k, behind: state.place.behind, swept: state.place.swept + k - state.place.ahead}
            if state.place.behind > behind:
                raise DecodingError.Overflow if not RaggedCursor::retreat(state.band.after_sums[:], state.band.after_maxima[:], rows_of(state), ragged(state), state.place.behind, behind)
                state.place <- CursorPlace{ahead: state.place.ahead, behind: behind, swept: state.place.swept + state.place.behind - behind}

        # Sum all rows from both ends, and answer where the cursor then is.
        def sum(state: mutable CursorState&) -> CursorPlace error[DecodingError] can[Abort.Panic]:
            try settle(state, state.place.behind, 0)
            CursorPlace{ahead: state.place.ahead, behind: 0, swept: 0}

        def summed(state: mutable CursorState) -> CursorState error[DecodingError] can[Abort.Panic]:
            state.place <- try sum(&state)
            state

        # Rows without any weight but that of the state before the first position and the one after the last.
        def begun(limits: BandLimits) -> CursorBand can[Memory.Allocate, Abort.Panic]:
            offsets: darray[i64] =
                for k, low in limits.low.enumerate() |offsets: darray[i64] = [0 for _ in 0..<(limits.low.count + 1)]| -> offsets:
                    offsets[k + 1] <- offsets[k] + (limits.high[k] - low + 1 if limits.high[k] >= low else 0)
            cells, starting, ending =
                last: i64 = limits.low.count.i64() - 1
                starting: i64 = 1 - limits.low[0] if limits.low[0] <= 1 and limits.high[0] >= 1 else -1
                ending: i64 = offsets[last] - limits.low[last] if limits.low[last] <= 0 and limits.high[last] >= 0 else -1
                (offsets[last + 1], starting, ending)
            CursorBand{limits: limits, offsets: offsets, before_sums: alone(cells, starting), before_maxima: alone(cells, starting), after_sums: alone(cells, ending), after_maxima: alone(cells, ending)}

        def alone(cells: i64, place: i64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [0.0 if cell == place else UNREACHABLE for cell in 0..<cells]

    public:
        # The rows of a band summed from both ends. The rows must hold log weights over arities.
        def opened(rows: ReadRows, limits: BandLimits) -> CursorState error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            alphabet: darray[i64] =
                length: i64 = SequenceRows::length(rows)
                [arity if arity <= length else length for arity in rows.alphabet]
            order: darray[i64] = RaggedCursor::ascending(alphabet[:])
            try summed(CursorState{weights: rows.weights.clone(), alphabet: alphabet, order: order, band: begun(limits), place: CursorPlace{ahead: 0, behind: SequenceRows::length(rows), swept: 0}})

        # Give the cursor another band, and sum its rows from both ends.
        def rebanded(state: mutable CursorState&, limits: BandLimits) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            state.band <- begun(limits)
            state.place <- CursorPlace{ahead: 0, behind: length(state), swept: 0}
            state.place <- try sum(state)

        def length(state: CursorState&) -> i64 can[Abort.Panic]:
            state.band.limits.low.count.i64() - 1

        def rows(state: CursorState&) -> ReadRows:
            rows_of(state)

        # The log of all weight, and the best sequence's, when position K reads LOG_ROW instead.
        def scores(state: mutable CursorState&, k: i64, log_row: view[f64]) -> BandScore error[DecodingError] can[Abort.Panic]:
            raise DecodingError.Shape if k < 0 or k >= length(state) or log_row.len != state.alphabet.count
            raise DecodingError.Malformed if not LogWeights::valid(log_row)
            try settle(state, k, k + 1)
            get RaggedCursor::scored(before(state), after(state), state.alphabet[:], ragged(state), k, log_row) else raise DecodingError.Overflow

        # The scores with the weights as they are.
        def current(state: mutable CursorState&, k: i64) -> BandScore error[DecodingError] can[Abort.Panic]:
            raise DecodingError.Shape if k < 0 or k >= length(state)
            try settle(state, k, k + 1)
            get RaggedCursor::scored(before(state), after(state), state.alphabet[:], ragged(state), k, state.weights[k * state.alphabet.count.i64():(k + 1) * state.alphabet.count.i64()]) else raise DecodingError.Overflow

        # The best sequence, traced from position K, and its log weight. Without any the weight is minus infinity and
        # there are no arities.
        def best(state: mutable CursorState&, k: i64) -> BestInBand error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if k < 0 or k >= length(state)
            try settle(state, k, k + 1)
            get RaggedCursor::traced(state.band.before_maxima[:], state.band.after_maxima[:], rows_of(state), ragged(state), k, state.order[:]) else raise DecodingError.Overflow

        # Let position K read LOG_ROW from now on. What depends on it is summed anew when it is next asked for.
        def replace(state: mutable CursorState&, k: i64, log_row: view[f64]) -> void error[DecodingError] can[Abort.Panic]:
            raise DecodingError.Shape if k < 0 or k >= length(state) or log_row.len != state.alphabet.count
            raise DecodingError.Malformed if not LogWeights::valid(log_row)
            for column, weight in log_row.enumerate() |state|:
                state.weights[k * state.alphabet.count.i64() + column.i64()] <- weight
            state.place <- CursorPlace{ahead: k if state.place.ahead > k else state.place.ahead, behind: k + 1 if state.place.behind < k + 1 else state.place.behind, swept: state.place.swept}

        # Weigh a row for position K, and keep it.
        def climb(state: mutable CursorState&, k: i64, log_row: view[f64]) -> BandScore error[DecodingError] can[Abort.Panic]:
            score: BandScore = try scores(state, k, log_row)
            try replace(state, k, log_row)
            score
