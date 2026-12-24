# Terms written in prefix order: each symbol is followed by its subterms, as many as its arity (THEORY §21.3).
module PrefixTerms:
    private:
        # The symbols whose subterms are still to come, outermost first, and how many each still awaits.
        struct OpenSymbols:
            places: mutable darray[i64]
            missing: mutable darray[i64]
            depth: mutable i64

        def none_open(length: usize) -> OpenSymbols can[Memory.Allocate, Abort.Panic]:
            OpenSymbols{places: [0 for _ in 0..<length], missing: [0 for _ in 0..<length], depth: 0}

        # Give the innermost open symbol its next subterm.
        def taken(open: mutable OpenSymbols&) -> void can[Abort.Panic]:
            requires open.depth > 0
            open.missing[open.depth - 1] <- open.missing[open.depth - 1] - 1
            open.depth <- open.depth - 1 if open.missing[open.depth - 1] == 0 else open.depth

        def opened(open: mutable OpenSymbols&, place: i64, arity: i64) -> void can[Abort.Panic]:
            return if arity == 0
            open.places[open.depth] <- place
            open.missing[open.depth] <- arity
            open.depth <- open.depth + 1

    public:
        # Check a prefix tree of arbitrary nonnegative arities without building it.
        def valid(arities: view[i64]) -> bool can[Abort.Panic]:
            return false if arities.len == 0
            pending: i64 =
                for k, arity in arities.enumerate() |pending: i64 = 1| -> pending:
                    # The previous step ensures pending <= m - k, so this guard
                    # bounds the next counter before performing the addition.
                    return false if pending == 0 or arity < 0 or arity > arities.len.i64() - k.i64() - pending
                    pending <- pending - 1 + arity
            pending == 0

        # Parse arities 0, 1, 2 into two child slots per symbol; empty means invalid.
        def binary(arities: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if arities.len == 0
            slots, open =
                for k, arity in arities.enumerate() |slots: darray[i64] = [-1 for _ in 0..<(2 * arities.len)], open: OpenSymbols = none_open(arities.len)| -> (slots, open):
                    return [] if arity < 0 or arity > 2 or (k > 0 and open.depth == 0)
                    if k > 0:
                        _ = |slots|
                            parent: i64 = open.places[open.depth - 1]
                            slots[2 * parent + (0 if slots[2 * parent] < 0 else 1)] <- k.i64()
                        taken(&open)
                    opened(&open, k.i64(), arity)
            slots if open.depth == 0 else []

        # Parse general arities into offsets followed by contiguous child indices.
        def children(arities: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return [] if arities.len == 0
            slots, open =
                length: i64 = arities.len.i64()
                offsets: darray[i64] =
                    for k, arity in arities.enumerate() |offsets: darray[i64] = [0 for _ in 0..<(length + 1)]| -> offsets:
                        return [] if arity < 0 or arity > length - 1 - offsets[k]
                        offsets[k + 1] <- offsets[k] + arity
                return [] if offsets[length] != length - 1
                for k, arity in arities.enumerate() |slots: darray[i64] = [offsets[place] if place <= length else 0 for place in 0..<(2 * length)], open: OpenSymbols = none_open(arities.len)| -> (slots, open):
                    if k > 0:
                        return [] if open.depth == 0
                        slots[length + 1 + offsets[open.places[open.depth - 1] + 1] - open.missing[open.depth - 1]] <- k.i64()
                        taken(&open)
                    opened(&open, k.i64(), arity)
            slots if open.depth == 0 else []
