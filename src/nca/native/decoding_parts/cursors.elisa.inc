# The banded cursor of THEORY §23.4. Row `k` holds the log weights of states `low[k] ..= high[k]` at `offsets[k]` and
# onwards. Its owner keeps the rows current around a cursor, and these functions recompute them in place.
struct RaggedRows:
    low: view[i64]
    high: view[i64]
    offsets: view[i64]

module Bands:
    private:
        @inline(always)
        def larger(a: i64, b: i64) -> i64:
            a if a > b else b

        @inline(always)
        def smaller(a: i64, b: i64) -> i64:
            a if a < b else b

    public:
        # Where state N of row K is kept.
        @inline(always)
        def place(rows: RaggedRows, k: i64, n: i64) -> i64 can[Abort.Panic]:
            rows.offsets[k] + n - rows.low[k]

        @inline(always)
        def shared(a: StateRun, b: StateRun) -> StateRun:
            StateRun{first: larger(a.first, b.first), last: smaller(a.last, b.last)}

        # The in-band states `n >= 1` of row K whose successors `n - 1 + arity` are in band in the next row.
        @inline(always)
        def moves(rows: RaggedRows, k: i64, arity: i64) -> StateRun can[Abort.Panic]:
            StateRun{first: larger(larger(rows.low[k], 1), rows.low[k + 1] + 1 - arity), last: smaller(rows.high[k], rows.high[k + 1] + 1 - arity)}

        # Enclose all reachable sum or maximum states; interior holes are retained.
        def support(sums: view[f64], maxima: view[f64], rows: RaggedRows, k: i64) -> StateRun can[Abort.Panic]:
            first: i64 =
                for n in rows.low[k]..<(rows.high[k] + 1) |first: i64 = rows.high[k] + 1| -> first:
                    if sums[place(rows, k, n)] != UNREACHABLE or maxima[place(rows, k, n)] != UNREACHABLE:
                        first <- n
                        break
            last: i64 =
                for back in 0..<(rows.high[k] - first + 1) |last: i64 = first - 1| -> last:
                    n: i64 = rows.high[k] - back
                    if sums[place(rows, k, n)] != UNREACHABLE or maxima[place(rows, k, n)] != UNREACHABLE:
                        last <- n
                        break
            StateRun{first: first, last: last}

        def ordered(alphabet: view[i64]) -> bool can[Abort.Panic]:
            all j in 1..<alphabet.len where alphabet[j] >= alphabet[j - 1]

# The sum and the best weight over a band, without a cursor (THEORY §23.3).
struct BandPass:
    log_z: f64
    log_x: f64
    arities: darray[i64]

module BandedFormat:
    private:
        def traced(alphabet: view[i64], choices: view[i64], size: i64, length: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for back in 0..<length |arities: darray[i64] = [0 for _ in 0..<length], state: i64 = 0| -> arities:
                arity: i64 = alphabet[choices[(length - back) * size + state]]
                arities[length - back - 1] <- arity
                state <- state + 1 - arity

    public:
        # Null where no accepted path stays in the band. Raises where finite weights have no finite sum.
        def passed(rows: ReadRows, low: view[i64], high: view[i64]) -> BandPass? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            length: i64 = low.len.i64() - 1
            return null if high.len != low.len or not matrix_shape(rows.weights.len.i64(), length, SequenceRows::width(rows))
            return null if low[0] > 1 or high[0] < 1 or low[length] > 0 or high[length] < 0 or any arity in rows.alphabet where arity < 0
            sums, maxima, choices =
                band: RaggedRows = RaggedRows{low: low, high: high, offsets: low[0:0]}
                for k in 0..<length |sums: darray[f64] = [0.0 if place == 1 else UNREACHABLE for place in 0..<(2 * (length + 2))], maxima: darray[f64] = [0.0 if place == 1 else UNREACHABLE for place in 0..<(2 * (length + 2))], choices: darray[i64] = [0 for _ in 0..<((length + 1) * (length + 2))]| -> (sums, maxima, choices):
                    here: i64 = (k % 2) * (length + 2)
                    next: i64 = ((k + 1) % 2) * (length + 2)
                    for state in low[k + 1]..<(high[k + 1] + 1) |sums, maxima|:
                        sums[next + state] <- UNREACHABLE
                        maxima[next + state] <- UNREACHABLE
                    for j in 0..<SequenceRows::width(rows) |sums, maxima, choices|:
                        step: f64 = rows.weights[k * SequenceRows::width(rows) + j]
                        continue if step == UNREACHABLE
                        run: StateRun = Bands::moves(band, k, rows.alphabet[j])
                        for state in run.first..<(run.last + 1) |sums, maxima, choices|:
                            target: i64 = next + state - 1 + rows.alphabet[j]
                            if sums[here + state] != UNREACHABLE:
                                raise DecodingError.Overflow if not finite(sums[here + state] + step)
                                sums[target] <- LogWeights::add(sums[target], sums[here + state] + step)
                            continue if maxima[here + state] == UNREACHABLE
                            raise DecodingError.Overflow if not finite(maxima[here + state] + step)
                            if maxima[here + state] + step > maxima[target]:
                                maxima[target] <- maxima[here + state] + step
                                choices[(k + 1) * (length + 2) + target - next] <- j
            return null if sums[(length % 2) * (length + 2)] == UNREACHABLE
            BandPass{log_z: sums[(length % 2) * (length + 2)], log_x: maxima[(length % 2) * (length + 2)], arities: traced(rows.alphabet, choices[:], length + 2, length)}

# The log masses and best log weights of one direction's rows.
struct CursorRows:
    sums: view[f64]
    maxima: view[f64]

struct BandScore:
    log_z: f64
    log_x: f64

struct BestInBand:
    log_weight: f64
    arities: darray[i64]

# Moving a cursor's rows on, scoring a row between them, and tracing the best sequence through them.
module RaggedCursor:
    private:
        # The masses of one direction's sums and maxima, and the class that enters.
        @inline(always)
        def joined(sum: f64, incoming: f64) -> f64:
            incoming if sum == UNREACHABLE else LogWeights::add_present(sum, incoming)

        # The part of the traceback from the cursor to the start: the best way into state BEFORE at each position.
        def trace_back(maxima: view[f64], rows: ReadRows, band: RaggedRows, order: view[i64], k: i64, state: i64, arities: mutable view[i64]) -> void can[Abort.Panic]:
            for back in 0..<k |arities, before: i64 = state|:
                source, chosen =
                    i: i64 = k - 1 - back
                    for j in order |best: f64 = UNREACHABLE, source: i64 = 1, chosen: i64 = -1| -> (source, chosen):
                        n: i64 = before + 1 - rows.alphabet[j]
                        # Later arities lead to still lower states.
                        break if n < 1 or n < band.low[i]
                        continue if n > band.high[i]
                        candidate: f64 = maxima[Bands::place(band, i, n)] + rows.weights[i * SequenceRows::width(rows) + j]
                        if candidate > best or (candidate == best and candidate != UNREACHABLE and j < chosen):
                            best, source, chosen <- (candidate, n, j)
                arities[k - 1 - back] <- rows.alphabet[chosen] if chosen >= 0 else 0
                before <- source

        # The part from the cursor to the end: the best way on from state AFTER at each position.
        def trace_on(maxima: view[f64], rows: ReadRows, band: RaggedRows, order: view[i64], k: i64, state: i64, arities: mutable view[i64]) -> void can[Abort.Panic]:
            for i in (k + 1)..<arities.len.i64() |arities, after: i64 = state|:
                target, chosen =
                    for j in order |best: f64 = UNREACHABLE, target: i64 = 0, chosen: i64 = -1| -> (target, chosen):
                        n: i64 = after - 1 + rows.alphabet[j]
                        # Later arities lead to still higher states.
                        break if after < 1 or rows.alphabet[j] > band.high[i + 1] or n > band.high[i + 1]
                        continue if n < band.low[i + 1]
                        candidate: f64 = rows.weights[i * SequenceRows::width(rows) + j] + maxima[Bands::place(band, i + 1, n)]
                        if candidate > best or (candidate == best and candidate != UNREACHABLE and j < chosen):
                            best, target, chosen <- (candidate, n, j)
                arities[i] <- rows.alphabet[chosen] if chosen >= 0 else 0
                after <- target

    public:
        # Recompute the forward rows after START up to STOP. False where finite weights have no finite sum.
        def advance(sums: mutable view[f64], maxima: mutable view[f64], rows: ReadRows, band: RaggedRows, start: i64, stop: i64) -> bool can[Abort.Panic]:
            _ =
                ordered: bool = Bands::ordered(rows.alphabet)
                for i in start..<stop |sums, maxima|:
                    for cell in band.offsets[i + 1]..<(band.offsets[i + 1] + band.high[i + 1] - band.low[i + 1] + 1) |sums, maxima|:
                        sums[cell] <- UNREACHABLE
                        maxima[cell] <- UNREACHABLE
                    active: StateRun = Bands::support(sums, maxima, band, i)
                    continue if active.first > active.last
                    for j in 0..<SequenceRows::width(rows) |sums, maxima|:
                        break if ordered and rows.alphabet[j] > band.high[i + 1] + 1 - (active.first if active.first > 1 else 1)
                        step: f64 = rows.weights[i * SequenceRows::width(rows) + j]
                        continue if step == UNREACHABLE
                        run: StateRun = Bands::shared(Bands::moves(band, i, rows.alphabet[j]), active)
                        for n in run.first..<(run.last + 1) |sums, maxima|:
                            source: i64 = Bands::place(band, i, n)
                            cell: i64 = Bands::place(band, i + 1, n - 1 + rows.alphabet[j])
                            if sums[source] != UNREACHABLE:
                                return false if not finite(sums[source] + step)
                                sums[cell] <- joined(sums[cell], sums[source] + step)
                            return false if maxima[source] != UNREACHABLE and not finite(maxima[source] + step)
                            maxima[cell] <- maxima[source] + step if maxima[source] + step > maxima[cell] else maxima[cell]
            true

        # Recompute the backward rows before START down to STOP.
        def retreat(sums: mutable view[f64], maxima: mutable view[f64], rows: ReadRows, band: RaggedRows, start: i64, stop: i64) -> bool can[Abort.Panic]:
            _ =
                ordered: bool = Bands::ordered(rows.alphabet)
                for back in 0..<(start - stop) |sums, maxima|:
                    i: i64 = start - 1 - back
                    for cell in band.offsets[i]..<(band.offsets[i] + band.high[i] - band.low[i] + 1) |sums, maxima|:
                        sums[cell] <- UNREACHABLE
                        maxima[cell] <- UNREACHABLE
                    active: StateRun = Bands::support(sums, maxima, band, i + 1)
                    continue if active.first > active.last
                    for j in 0..<SequenceRows::width(rows) |sums, maxima|:
                        arity: i64 = rows.alphabet[j]
                        break if ordered and arity > active.last + 1 - (band.low[i] if band.low[i] > 1 else 1)
                        step: f64 = rows.weights[i * SequenceRows::width(rows) + j]
                        continue if step == UNREACHABLE
                        run: StateRun = Bands::shared(Bands::moves(band, i, arity), StateRun{first: active.first + 1 - arity, last: active.last + 1 - arity})
                        for n in run.first..<(run.last + 1) |sums, maxima|:
                            cell: i64 = Bands::place(band, i, n)
                            source: i64 = Bands::place(band, i + 1, n - 1 + arity)
                            if sums[source] != UNREACHABLE:
                                return false if not finite(sums[source] + step)
                                sums[cell] <- joined(sums[cell], sums[source] + step)
                            return false if maxima[source] != UNREACHABLE and not finite(maxima[source] + step)
                            maxima[cell] <- maxima[source] + step if maxima[source] + step > maxima[cell] else maxima[cell]
            true

        # The in-band states from which class ARITY links mass before position K to mass after it.
        @inline(always)
        def linked(band: RaggedRows, k: i64, arity: i64, before: StateRun, after: StateRun) -> StateRun can[Abort.Panic]:
            Bands::shared(Bands::shared(Bands::moves(band, k, arity), before), StateRun{first: after.first + 1 - arity, last: after.last + 1 - arity})

        # The log of all weight and the best weight in the band when position K reads LOG_ROW, from the rows before
        # and after it. Null where finite weights have no finite sum.
        def scored(before: CursorRows, after: CursorRows, alphabet: view[i64], band: RaggedRows, k: i64, log_row: view[f64]) -> BandScore? can[Abort.Panic]:
            ordered: bool = Bands::ordered(alphabet)
            left: StateRun = Bands::support(before.sums, before.maxima, band, k)
            right: StateRun = Bands::support(after.sums, after.maxima, band, k + 1)
            return BandScore{log_z: UNREACHABLE, log_x: UNREACHABLE} if left.first > left.last or right.first > right.last
            for j, arity in alphabet.enumerate() |total: f64 = UNREACHABLE, log_x: f64 = UNREACHABLE| -> BandScore{log_z: total, log_x: log_x}:
                break if ordered and arity > right.last + 1 - (left.first if left.first > 1 else 1)
                continue if log_row[j] == UNREACHABLE
                run: StateRun = linked(band, k, arity, left, right)
                for n in run.first..<(run.last + 1) |total, log_x|:
                    here: i64 = Bands::place(band, k, n)
                    next: i64 = Bands::place(band, k + 1, n - 1 + arity)
                    if before.sums[here] != UNREACHABLE and after.sums[next] != UNREACHABLE:
                        incoming: f64 = before.sums[here] + log_row[j] + after.sums[next]
                        return null if not finite(incoming)
                        total <- joined(total, incoming)
                    if before.maxima[here] != UNREACHABLE and after.maxima[next] != UNREACHABLE:
                        candidate: f64 = before.maxima[here] + log_row[j] + after.maxima[next]
                        return null if not finite(candidate)
                        log_x <- candidate if candidate > log_x else log_x

        # The best sequence in the band and its log weight, with the maxima before position K and after it current
        # (THEORY §23.4, Theorem 23.10): the best state and arity at K, then the best way back from there and the best
        # way on. ORDER names the classes from the least arity to the largest; among equals the first class wins.
        # Null where finite weights have no finite sum. A band without sequences has no weight and no arities.
        def traced(before: view[f64], after: view[f64], rows: ReadRows, band: RaggedRows, k: i64, order: view[i64]) -> BestInBand? can[Memory.Allocate, Abort.Panic]:
            log_x, state, chosen =
                left: StateRun = Bands::support(before, before, band, k)
                right: StateRun = Bands::support(after, after, band, k + 1)
                for j, arity in rows.alphabet.enumerate() |log_x: f64 = UNREACHABLE, state: i64 = 0, chosen: i64 = 0| -> (log_x, state, chosen):
                    reading: f64 = rows.weights[k * SequenceRows::width(rows) + j.i64()]
                    continue if reading == UNREACHABLE
                    run: StateRun = linked(band, k, arity, left, right)
                    for n in run.first..<(run.last + 1) |log_x, state, chosen|:
                        candidate: f64 =
                            prefix: f64 = before[Bands::place(band, k, n)]
                            suffix: f64 = after[Bands::place(band, k + 1, n - 1 + arity)]
                            UNREACHABLE if prefix == UNREACHABLE or suffix == UNREACHABLE else finite_sum(prefix + reading + suffix)
                        return null if candidate != candidate
                        log_x, state, chosen <- (candidate, n, j.i64()) if candidate > log_x else (log_x, state, chosen)
            return BestInBand{log_weight: log_x, arities: []} if log_x == UNREACHABLE
            arities: mutable darray[i64] = [rows.alphabet[chosen] if place == k else 0 for place in 0..<(band.low.len.i64() - 1)]
            trace_back(before, rows, band, order, k, state, arities[:])
            trace_on(after, rows, band, order, k, state - 1 + rows.alphabet[chosen], arities[:])
            BestInBand{log_weight: log_x, arities: arities}

        # The classes from the least arity to the largest, equal ones in their own order.
        def ascending(alphabet: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [column.i64() for column in 0..<alphabet.len] if Bands::ordered(alphabet)
            for column, arity in alphabet.enumerate() |order: darray[i64] = [0 for _ in alphabet]| -> order:
                place: i64 =
                    for back in 0..<column.i64() |place: i64 = column.i64()| -> place:
                        break if alphabet[order[place - 1]] <= arity
                        order[place] <- order[place - 1]
                        place <- place - 1
                order[place] <- column.i64()
