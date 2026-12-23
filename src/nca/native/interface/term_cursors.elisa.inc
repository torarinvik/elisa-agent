"""
Decoding step by step (THEORY §23.4). A cursor keeps the sums before and after a position, so that a new row for it is
weighed against all other positions without summing them again, as when one reading after another is refined.

`term_cursor_open` sums a sequence's rows. With `centre`, one counter value before each position and after the last,
only the states within `half` of it count; without, all do. `term_cursor_scores` writes the log of all terms'
weight and the best term's log weight as they would be if position k read `log_row`. `term_cursor_climb` writes them
too, and keeps the row. `term_cursor_best` traces the best term from position k, and answers 129 where none has
weight. Calls cost least where k is near that of the call before.

`term_band_open` instead follows the likeliest classes and widens its band by itself, as `terms_decode_banded` does, whose
`numbers` and `counts` the other calls fill as well. `term_band_result` decodes as things stand, and `term_band_climb`
after giving position k a new row of log probabilities. `term_band_bound` writes an upper bound on the log of all
terms' weight, first giving position k the row where it is not empty. `term_band_risk` bounds the risk of any term, also
outside the band, and answers 128 where no result or bound was asked for since the last new row.
"""
struct KeptCursor:
    memory: owned region
    state: mutable CursorState @memory

struct KeptBand:
    memory: owned region
    state: mutable CertifiedCursor @memory

module TermCursorInterface:
    private:
        const Success: i32 = DecodingStatus::Success
        const Shape: i32 = DecodingStatus::Shape

        def cursor_at(handle: uintptr) -> mutable KeptCursor& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable KeptCursor&] can Unsafe.PointerCast

        def band_at(handle: uintptr) -> mutable KeptBand& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable KeptBand&] can Unsafe.PointerCast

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

        def kept_cursor(rows: ReadRows, centre: view[i64], half: i64) -> KeptCursor error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try FormatDecoder::check(rows, Rows::length(rows))
            raise DecodingError.Shape if rows.weights.len == 0
            region memory(4096)
            KeptCursor{memory: move memory, state: try FormatCursors::opened(rows, try limits_of(rows, centre, half))}

        def kept_band(rows: ReadRows, slack: f64) -> KeptBand error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptBand{memory: move memory, state: try BandCursors::opened(rows, slack)}

        def settled_cursor(value: KeptCursor, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(KeptCursor))
                assert address != 0
                _ =
                    place: mutable KeptCursor& = cursor_at(address)
                    place[0] <- move value
                address
            Success

        def settled_band(value: KeptBand, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(KeptBand))
                assert address != 0
                _ =
                    place: mutable KeptBand& = band_at(address)
                    place[0] <- move value
                address
            Success

        def dropped_cursor(value: KeptCursor) -> void can[Memory.Release]:
            destroy value

        def dropped_band(value: KeptBand) -> void can[Memory.Release]:
            destroy value

        def scored(score: BandScore, scores: mutable view[f64]) -> i32 can[Abort.Panic]:
            scores[0] <- score.log_z
            scores[1] <- score.log_x
            Success

        def traced(best: BestInBand, arities: mutable view[i64], log_weight: mutable view[f64]) -> i32 can[Abort.Panic]:
            return DecodingStatus::Empty if best.arities.count == 0
            Rows::copied(best.arities[:], arities)
            DecodingStatus::told(best.log_weight, log_weight)

        def certified(result: BandAnswer?, arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            found: BandAnswer = get result else return DecodingStatus::Empty
            return Shape if arities.len != found.arities.count
            Rows::copied(found.arities[:], arities)
            counts[0] <- 1 if found.exact else 0
            counts[1] <- found.changes
            counts[2] <- found.half
            DecodingStatus::told(found.risk, numbers)

        def bounded(result: f64?, log_bound: mutable view[f64]) -> i32 can[Abort.Panic]:
            value: f64 = get result else return DecodingStatus::Empty
            DecodingStatus::told(value, log_bound)

        # A band may outgrow its arrays, whose place is the memory of the whole kept value. These therefore take that
        # value, and not its state alone.
        def result_of(kept: mutable KeptBand&, k: i64) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try BandCursors::result(&kept.state, k)

        def climbed(kept: mutable KeptBand&, k: i64, log_row: view[f64]) -> BandAnswer? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try BandCursors::climb(&kept.state, k, log_row)

        def bound_of(kept: mutable KeptBand&, k: i64, log_row: view[f64]) -> f64? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if log_row.len == 0:
                try BandCursors::normalizer(&kept.state, k)
            else:
                try BandCursors::climb_normalizer(&kept.state, k, log_row)

        def risk_of(kept: mutable KeptBand&, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try BandCursors::sequence_risk(&kept.state, selected)

    public:
        def open(log_weights: view[f64], alphabet: view[i64], centre: view[i64], half: i64, cursor: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if cursor.len != 1
            catch kept_cursor(ReadRows{weights: log_weights, alphabet: alphabet}, centre, half):
                kept: settled_cursor(move kept, cursor)
                error reason: DecodingStatus::refused(reason)

        def scores(cursor: uintptr, k: i64, log_row: view[f64], scores: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if cursor == 0 or scores.len != 2
            catch (FormatCursors::scores(&cursor_at(cursor).state, k, log_row)):
                score: scored(score, scores)
                error reason: DecodingStatus::refused(reason)

        def climb(cursor: uintptr, k: i64, log_row: view[f64], scores: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if cursor == 0 or scores.len != 2
            catch (FormatCursors::climb(&cursor_at(cursor).state, k, log_row)):
                score: scored(score, scores)
                error reason: DecodingStatus::refused(reason)

        def best(cursor: uintptr, k: i64, arities: mutable view[i64], log_weight: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if cursor == 0 or log_weight.len != 1 or arities.len.i64() != FormatCursors::length(&cursor_at(cursor).state)
            catch (FormatCursors::best(&cursor_at(cursor).state, k)):
                found: traced(found, arities, log_weight)
                error reason: DecodingStatus::refused(reason)

        def close(cursor: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if cursor == 0
            region place_scope:
                place: mutable KeptCursor& = cursor_at(cursor)
                dropped_cursor(move place[0])
            free(cursor.cast[heap void&] can Unsafe.PointerCast)

        def open_band(log_weights: view[f64], alphabet: view[i64], slack: f64, band: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if band.len != 1
            catch kept_band(ReadRows{weights: log_weights, alphabet: alphabet}, slack):
                kept: settled_band(move kept, band)
                error reason: DecodingStatus::refused(reason)

        def result(band: uintptr, k: i64, arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if band == 0 or numbers.len != 1 or counts.len != 3
            catch (result_of(band_at(band), k)):
                found: certified(found, arities, numbers, counts)
                error reason: DecodingStatus::refused(reason)

        def climb_band(band: uintptr, k: i64, log_row: view[f64], arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if band == 0 or numbers.len != 1 or counts.len != 3
            catch (climbed(band_at(band), k, log_row)):
                found: certified(found, arities, numbers, counts)
                error reason: DecodingStatus::refused(reason)

        def bound(band: uintptr, k: i64, log_row: view[f64], log_bound: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if band == 0 or log_bound.len != 1
            catch (bound_of(band_at(band), k, log_row)):
                found: bounded(found, log_bound)
                error reason: DecodingStatus::refused(reason)

        def risk(band: uintptr, selected: view[i64], chance: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if band == 0 or chance.len != 1
            catch (risk_of(band_at(band), selected)):
                value: DecodingStatus::told(value, chance)
                error reason: DecodingStatus::refused(reason)

        def close_band(band: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if band == 0
            region place_scope:
                place: mutable KeptBand& = band_at(band)
                dropped_band(move place[0])
            free(band.cast[heap void&] can Unsafe.PointerCast)

export fn elisa_agent_term_cursor_open(log_weights: view[f64], alphabet: view[i64], centre: view[i64], half: i64, cursor: mutable view[uintptr]) -> i32 = TermCursorInterface::open
export fn elisa_agent_term_cursor_scores(cursor: uintptr, k: i64, log_row: view[f64], scores: mutable view[f64]) -> i32 = TermCursorInterface::scores
export fn elisa_agent_term_cursor_climb(cursor: uintptr, k: i64, log_row: view[f64], scores: mutable view[f64]) -> i32 = TermCursorInterface::climb
export fn elisa_agent_term_cursor_best(cursor: uintptr, k: i64, arities: mutable view[i64], log_weight: mutable view[f64]) -> i32 = TermCursorInterface::best
export fn elisa_agent_term_cursor_close(cursor: uintptr) -> void = TermCursorInterface::close
export fn elisa_agent_term_band_open(log_weights: view[f64], alphabet: view[i64], slack: f64, band: mutable view[uintptr]) -> i32 = TermCursorInterface::open_band
export fn elisa_agent_term_band_result(band: uintptr, k: i64, arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 = TermCursorInterface::result
export fn elisa_agent_term_band_climb(band: uintptr, k: i64, log_row: view[f64], arities: mutable view[i64], numbers: mutable view[f64], counts: mutable view[i64]) -> i32 = TermCursorInterface::climb_band
export fn elisa_agent_term_band_bound(band: uintptr, k: i64, log_row: view[f64], log_bound: mutable view[f64]) -> i32 = TermCursorInterface::bound
export fn elisa_agent_term_band_risk(band: uintptr, selected: view[i64], chance: mutable view[f64]) -> i32 = TermCursorInterface::risk
export fn elisa_agent_term_band_close(band: uintptr) -> void = TermCursorInterface::close_band
