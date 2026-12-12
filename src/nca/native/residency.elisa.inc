error ResidencyError:
    InvalidSize
    InvalidBudget
    InvalidPage
    InvalidOutput
    TraceTooLong
    InvalidTime

module Residency:
    private:
        def prefix_sum(tree: view[i64], end: i64) -> i64 can[Abort.Panic]:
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

        def relocate(tree: mutable view[i64], before: i64, position: i64, amount: i64) -> void can[Abort.Panic]:
            requires before >= 0 and before < tree.len and position > 0 and position < tree.len
            if before > 0:
                add(tree, before, -amount)
            add(tree, position, amount)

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
        def replay(sizes: view[i64], trace: view[i64], budgets: view[i64], misses: mutable view[i64], entries: i64 = 9223372036854775807) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic]:
            try validate(sizes, budgets, misses.len.i64())
            # Each working array uses signed 64-bit byte offsets and a sentinel slot.
            raise ResidencyError.TraceTooLong if trace.len >= 1152921504606846975
            raise ResidencyError.InvalidBudget if budgets.len >= 1152921504606846975
            raise ResidencyError.InvalidBudget if entries < 0
            stops, reads =
                # Reverse positions make the most recent touches a prefix.
                # Only track ranks when the entry limit can bind.
                slots: i64 = trace.len.i64() + 1
                ranks: i64 = slots if entries < sizes.len else 0
                for index, token in trace.enumerate() |tree: mutable darray[i64] = [0 for _ in 0..<slots], counts: mutable darray[i64] = [0 for _ in 0..<ranks], last: mutable darray[i64] = [0 for _ in sizes], stops: mutable darray[i64] = [0 for _ in 0..<(budgets.len.i64() + 1)], reads: mutable i64 = 0| -> (stops, reads):
                    page: i64 = token if token >= 0 else -(token + 1)
                    raise ResidencyError.InvalidPage if page >= sizes.len
                    last[page] <- |tree, counts, stops, reads|
                        position: i64 = trace.len.i64() - index.i64()
                        _ = |tree, counts, stops, reads|
                            before: i64 = last[page]
                            if token >= 0:
                                reads += 1
                                end: i64 =
                                    if before == 0 or (ranks > 0 and prefix_sum(counts[0:counts.count], before) > entries):
                                        budgets.len.i64()
                                    else:
                                        smaller(budgets, prefix_sum(tree[0:tree.count], before))
                                stops[end] <- stops[end] + 1
                            if ranks > 0:
                                relocate(counts[0:counts.count], before, position, 1)
                            relocate(tree[0:tree.count], before, position, sizes[page])
                        position
            # A read with stop j missed at every budget strictly below j.
            _ =
                for offset in 0..<budgets.len.i64() |misses, total: mutable i64 = 0| -> total:
                    index: i64 = budgets.len.i64() - offset - 1
                    total += stops[index + 1]
                    misses[index] <- total
            reads

# The four latest reads are newest first. A count of zero means the
# written address is the last touch. Unused history cells are zero.
module Hindsight:
    private:
        struct History:
            reads: i64
            last: i64
            second: i64
            third: i64
            fourth: i64

        def empty() -> History:
            History{reads: 0, last: 0, second: 0, third: 0, fourth: 0}

        def observed(history: History, step: i64) -> History:
            History{reads: history.reads + 1, last: step, second: history.last, third: history.second, fourth: history.third}

        def record(output: mutable view[i64], row: i64, written: i64, history: History, stop: i64, known: bool) -> void can[Abort.Panic]:
            requires row >= 0 and row < output.len.i64() / 9
            first: i64 = row * 9
            output[first] <- written
            output[first + 1] <- history.reads
            output[first + 2] <- history.last
            output[first + 3] <- history.second
            output[first + 4] <- history.third
            output[first + 5] <- history.fourth
            output[first + 6] <- written if history.reads == 0 else history.last
            output[first + 7] <- stop - output[first + 6]
            output[first + 8] <- 1 if known else 0

        def validate(written: view[i64], steps: view[i64], trace: view[i64], end: i64, output_size: usize) -> void error[ResidencyError] can[Abort.Panic]:
            raise ResidencyError.InvalidOutput if output_size / 9 < trace.len
            raise ResidencyError.InvalidTime if steps.len != trace.len or end < 0
            for index, token in trace.enumerate():
                page: i64 = token if token >= 0 else -(token + 1)
                raise ResidencyError.InvalidPage if page >= written.len
                raise ResidencyError.InvalidTime if index > 0 and steps[index] < steps[index - 1]
                raise ResidencyError.InvalidTime if steps[index] > end or written[page] < 0 or written[page] > steps[index]

    public:
        # Trace codes match Residency::replay. Disjoint output has room for
        # one row per touch. An initial read or a write starts an interval,
        # each later read closes one, and a rewrite replaces an open interval.
        def lessons(written: view[i64], steps: view[i64], trace: view[i64], end: i64, output: mutable view[i64]) -> i64 error[ResidencyError] can[Abort.Panic, Memory.Allocate]:
            try validate(written, steps, trace, end, output.len)
            histories, order, completed =
                for index, token in trace.enumerate() |histories: mutable darray[History] = [empty() for _ in written], seen: mutable darray[bool] = [false for _ in written], order: mutable darray[i64] = [], completed: mutable i64 = 0, output| -> (histories, order, completed):
                    page: i64 = token if token >= 0 else -(token + 1)
                    histories[page] <- |seen, order, completed, output|
                        if not seen[page]:
                            seen[page] <- true
                            order.push(page)
                        elif token >= 0:
                            record(output, completed, written[page], histories[page], steps[index], true)
                            completed += 1
                        empty() if token < 0 else observed(histories[page], steps[index])
            for page in order |row: mutable i64 = completed, output| -> row:
                record(output, row, written[page], histories[page], end, false)
                row += 1
