error ResidencyError:
    InvalidSize
    InvalidBudget
    InvalidPage
    InvalidOutput
    TraceTooLong

module Residency:
    private:
        def prefix_bytes(tree: view[i64], end: i64) -> i64 can[Abort.Panic]:
            requires end >= 0 and end < tree.len
            while index > 0 |index: mutable i64 = end, bytes: mutable i64 = 0| -> bytes:
                bytes += tree[index]
                index -= index & (-index)

        def add(tree: mutable view[i64], start: i64, change: i64) -> void can[Abort.Panic]:
            requires start > 0 and start < tree.len
            # Each visited cell covers the slot at start.
            while index < tree.len |tree, index: mutable i64 = start|:
                tree[index] <- tree[index] + change
                index += index & (-index)

        def smaller(budgets: view[i64], bytes: i64) -> i64 can[Abort.Panic]:
            first, _ =
                while first < end |first: mutable i64 = 0, end: mutable i64 = budgets.len.i64()| -> (first, end):
                    middle: i64 = first + (end - first) / 2
                    if budgets[middle] < bytes:
                        first <- middle + 1
                    else:
                        end <- middle
            first

        def validate(sizes: view[i64], budgets: view[i64], count: i64) -> void error[ResidencyError] can[Abort.Panic]:
            raise ResidencyError.InvalidOutput if count != budgets.len
            _ =
                for size in sizes |bytes: mutable i64 = 0| -> bytes:
                    raise ResidencyError.InvalidSize if size < 0 or size > 9223372036854775807 - bytes
                    bytes += size
            for index, budget in budgets.enumerate():
                raise ResidencyError.InvalidBudget if budget < 0 or (index > 0 and budgets[index - 1] > budget)

    public:
        # Inputs and output occupy disjoint storage. Each read is its page
        # index. A write is the bitwise complement of that index.
        def replay(sizes: view[i64], trace: view[i64], budgets: view[i64], misses: mutable view[i64]) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic]:
            try validate(sizes, budgets, misses.len.i64())
            # Each working array uses signed 64-bit byte offsets and a sentinel slot.
            raise ResidencyError.TraceTooLong if trace.len >= 1152921504606846975
            raise ResidencyError.InvalidBudget if budgets.len >= 1152921504606846975
            stops, reads =
                # The tree stores each seen page's bytes at its last access.
                # Subtracting the prefix strictly before that access measures
                # the recency prefix, through the page itself.
                for index, token in trace.enumerate() |tree: mutable darray[i64] = [0 for _ in 0..<(trace.len.i64() + 1)], last: mutable darray[i64] = [0 for _ in sizes], bytes: mutable i64 = 0, stops: mutable darray[i64] = [0 for _ in 0..<(budgets.len.i64() + 1)], reads: mutable i64 = 0| -> (stops, reads):
                    page: i64 = token if token >= 0 else -(token + 1)
                    raise ResidencyError.InvalidPage if page >= sizes.len
                    last[page] <- |tree, bytes, stops, reads|
                        position: i64 = index.i64() + 1
                        _ = |tree, bytes, stops, reads|
                            size: i64 = sizes[page]
                            bytes <- |tree, stops, reads|
                                before: i64 = last[page]
                                if token >= 0:
                                    reads += 1
                                    end: i64 =
                                        if before == 0:
                                            budgets.len.i64()
                                        else:
                                            smaller(budgets, bytes - prefix_bytes(tree[0:tree.count], before - 1))
                                    stops[end] <- stops[end] + 1
                                if before > 0:
                                    add(tree[0:tree.count], before, -size)
                                    bytes
                                else:
                                    bytes + size
                            add(tree[0:tree.count], position, size)
                        position
            # A read with stop j missed at every budget strictly below j.
            _ =
                for offset in 0..<budgets.len.i64() |misses, total: mutable i64 = 0| -> total:
                    index: i64 = budgets.len.i64() - offset - 1
                    total += stops[index + 1]
                    misses[index] <- total
            reads
