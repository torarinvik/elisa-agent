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
            total: i64 =
                for _ in 0..<size |value: mutable i64 = 1| -> value:
                    return [] if value > limit / arity
                    value <- value * arity
            peaks: darray[i64] = [peak(code, arity, size) for code in 0..<total]
            offsets: mutable darray[i64] =
                counts: darray[i64] =
                    for load in peaks |bins: mutable darray[i64] = [0 for _ in 0..<(size + 1)]| -> bins:
                        bins[load] <- bins[load] + 1
                for count in counts |cursor: mutable i64 = 0, starts: mutable darray[i64] = []| -> starts:
                    starts.push(cursor)
                    cursor += count
            for load in peaks |offsets, code: mutable i64 = 0, result: mutable darray[i64] = [0 for _ in 0..<total]| -> result:
                result[offsets[load]] <- code
                offsets[load] <- offsets[load] + 1
                code += 1
