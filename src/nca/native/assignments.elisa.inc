const MAX_BUCKET_CELLS: i64 = 9223372036854775807 / 8

error BucketError:
    InvalidRange
    InvalidKey

# Stable counting sort of indices for bounded, nonnegative keys.
module StableBuckets:
    private:
        @inline(always)
        def increment(bins: mutable view[i64], key: usize) -> void can[Abort.Panic]:
            requires key < bins.len
            bins[key] <- bins[key] + 1

    public:
        # Counts partition an existing sequence. Each cell becomes the
        # next free index in its run, including empty runs.
        @inline(always)
        def starts(counts: mutable darray[i64]) -> darray[i64] can[Abort.Panic]:
            for bucket in 0..<counts.count |cursor: mutable i64 = 0, counts| -> counts:
                count: i64 = counts[bucket]
                counts[bucket] <- cursor
                cursor += count

        def order(keys: view[i64], maximum: i64) -> darray[i64] error[BucketError] can[Memory.Allocate, Abort.Panic]:
            # Both the offsets and the permutation store i64 cells.
            raise BucketError.InvalidRange if maximum < 0 or maximum >= MAX_BUCKET_CELLS or keys.len > MAX_BUCKET_CELLS
            offsets: mutable darray[i64] =
                counts: mutable darray[i64] =
                    for load in keys |bins: mutable darray[i64] = [0 for _ in 0..<(maximum + 1)]| -> bins:
                        key: usize = load.usize()
                        raise BucketError.InvalidKey if key >= bins.count
                        increment(bins[0:bins.count], key)
                starts(counts)
            for load in keys |offsets, index: mutable i64 = 0, result: mutable darray[i64] = [0 for _ in 0..<keys.len]| -> result:
                result[offsets[load]] <- index
                offsets[load] <- offsets[load] + 1
                index += 1

# Stable base-arity assignments in increasing maximum load, then lexical order.
module Assignments:
    private:
        struct Load:
            code: i64
            count: i64

    public:
        # The last obligation is the least significant digit. Decode once
        # per assignment and keep the original order for every argument.
        effect Placement:
            def place(index: usize, argument: i64) -> void

        permission Destination:
            includes Placement

        def decode(arity: i64, code: i64, count: usize) -> void error[BucketError] can[Placement, Abort.Panic]:
            raise BucketError.InvalidRange if code < 0 or (arity <= 0 and count > 0)
            remaining: i64 =
                for offset in 0..<count |rest: mutable i64 = code| -> rest:
                    Placement.place(count - 1 - offset, rest % arity)
                    rest <- rest / arity
            raise BucketError.InvalidKey if remaining != 0

        def order(arity: i64, size: i64, limit: i64) -> darray[i64] error[BucketError] can[Memory.Allocate, Abort.Panic]:
            return [] if arity < 1 or size < 1 or limit < 1
            return [0] if arity == 1
            # For arity >= 2, 63 positions already exceed any i64 limit.
            return [] if size >= 63
            if size == 1:
                return [] if arity > limit
                raise BucketError.InvalidRange if arity > MAX_BUCKET_CELLS
                return [code for code in 0..<arity]
            peaks: darray[i64] =
                total: i64 =
                    for _ in 0..<size |value: mutable i64 = 1| -> value:
                        return [] if value > limit / arity
                        value <- value * arity
                raise BucketError.InvalidRange if total > MAX_BUCKET_CELLS
                # Stamp counters by code to avoid clearing arity cells per
                # assignment. At least two digits imply arity² <= total.
                for code in 0..<total |loads: mutable darray[Load] = [Load{code: -1, count: 0} for _ in 0..<arity], peaks: mutable darray[i64] = [0 for _ in 0..<total]| -> peaks:
                    peaks[code] <- |loads|
                        for _ in 0..<size |rest: mutable i64 = code, best: mutable i64 = 0, loads| -> best:
                            digit: i64 = rest % arity
                            rest <- rest / arity
                            count: i64 =
                                previous: Load = loads[digit]
                                previous.count + 1 if previous.code == code else 1
                            best <- count if count > best
                            loads[digit] <- Load{code: code, count: count}
            StableBuckets::order(peaks[0:peaks.count], size)
