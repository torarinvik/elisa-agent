# Stable counting sort of indices for bounded, nonnegative keys.
module StableBuckets:
    public:
        def order(keys: view[i64], maximum: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires maximum >= 0 and maximum < 9223372036854775807
            requires all key in keys where key >= 0 and key <= maximum
            offsets: mutable darray[i64] =
                counts: darray[i64] =
                    for load in keys |bins: mutable darray[i64] = [0 for _ in 0..<(maximum + 1)]| -> bins:
                        bins[load] <- bins[load] + 1
                for count in counts |cursor: mutable i64 = 0, starts: mutable darray[i64] = []| -> starts:
                    starts.push(cursor)
                    cursor += count
            for load in keys |offsets, index: mutable i64 = 0, result: mutable darray[i64] = [0 for _ in 0..<keys.len]| -> result:
                result[offsets[load]] <- index
                offsets[load] <- offsets[load] + 1
                index += 1

# Stable base-arity assignments in increasing maximum load, then lexical order.
module Assignments:
    private:
        def peak(code: i64, arity: i64, size: i64) -> i64 can[Abort.Panic]:
            requires arity > 1 and size > 0 and code >= 0
            # Count equal digits without a histogram proportional to the arity.
            for _ in 0..<size |rest: mutable i64 = code, best: mutable i64 = 0| -> best:
                repetitions: i64 =
                    for _ in 0..<size |other: mutable i64 = code, hits: mutable i64 = 0| -> hits:
                        hits += 1 if rest % arity == other % arity
                        other <- other / arity
                rest <- rest / arity
                best <- repetitions if repetitions > best

    public:
        def order(arity: i64, size: i64, limit: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if arity < 1 or size < 1 or limit < 1
            return [0] if arity == 1
            peaks: darray[i64] =
                total: i64 =
                    for _ in 0..<size |value: mutable i64 = 1| -> value:
                        return [] if value > limit / arity
                        value <- value * arity
                [peak(code, arity, size) for code in 0..<total]
            StableBuckets::order(peaks[0:peaks.count], size)
