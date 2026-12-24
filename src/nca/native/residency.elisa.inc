include "std:collections.elisa"
include "./resident_pages.elisa.inc"

error ResidencyError:
    InvalidSize
    InvalidBudget
    InvalidPage
    InvalidOutput
    TraceTooLong
    InvalidTime
    InvalidScore

effect PageToken:
    def store(index: usize, token: i64) -> bool

handler static CompactTokens(output: mutable view[i32]) for PageToken:
    def store(index: usize, token: i64) -> bool:
        return false if token > 2147483647 or token < -2147483648
        output[index] <- token.i32()
        true

handler static WideTokens(output: mutable view[i64]) for PageToken:
    def store(index: usize, token: i64) -> bool:
        output[index] <- token
        true

module Residency:
    private:
        def prefix_sum(tree: view[i64], end: i64) -> i64 can[Abort.Panic]:
            requires end >= 0 and end < tree.len
            while index > 0 |index: mutable i64 = end, bytes: mutable i64 = 0| -> bytes:
                bytes += tree[index]
                index -= index & (-index)

        def relocate(tree: mutable view[i64], before: i64, position: i64, amount: i64) -> void can[Abort.Panic]:
            requires position > 0 and position < tree.len and (before == 0 or (position < before and before < tree.len))
            # Reverse time puts the new slot before the old one. The first
            # ancestor covering both has zero net change, as do its parents.
            common: i64 =
                limit = before if before > 0 else tree.len.i64()
                while index < limit |tree, index: mutable i64 = position| -> index:
                    tree[index] <- tree[index] + amount
                    index += index & (-index)
            if before > 0:
                while index < common and index < tree.len |tree, index: mutable i64 = before|:
                    tree[index] <- tree[index] - amount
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
            try validate_sizes(sizes)
            raise ResidencyError.InvalidBudget if any budget in budgets where budget < 0

        def rising(budgets: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            rising: mutable darray[i64] = budgets.clone()
            sort[i64](rising, below)
            rising

        def below(left: i64, right: i64) -> bool:
            left < right

    public:
        def validate_sizes(sizes: view[i64]) -> void error[ResidencyError] can[Abort.Panic]:
            _ =
                for size in sizes |bytes: mutable i64 = 0| -> bytes:
                    raise ResidencyError.InvalidSize if size < 0 or size > 9223372036854775807 - bytes
                    bytes += size

        # A single snapshot has a stable byte length for every returned page.
        # Missing requests have no row and never enter the resident set.
        def replay_reads(points: view[i64], rows: view[i64], budgets: view[i64], misses: mutable view[i64], entries: i64) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            raise ResidencyError.InvalidPage if points.len % 2 != 0 or rows.len % 3 != 0 or rows.len / 3 > points.len / 2
            raise ResidencyError.TraceTooLong if rows.len / 3 >= 1152921504606846975
            # Every slot is below the number of returned rows, even with omissions.
            count = rows.len / 3
            if count <= 2147483648:
                compact: mutable darray[i32] = [0 for _ in 0..<count]
                can PageToken with CompactTokens(compact[:]):
                    sizes = try index_reads(points, rows) can Global{Read,Write}
                    return try replay_compact(sizes[:], compact[:], budgets, misses, entries)
            else:
                wide: mutable darray[i64] = [0 for _ in 0..<count]
                can PageToken with WideTokens(wide[:]):
                    sizes = try index_reads(points, rows) can Global{Read,Write}
                    return try replay(sizes[:], wide[:], budgets, misses, entries)

    private:
        def index_reads(points: view[i64], rows: view[i64]) -> darray[i64] error[ResidencyError] can[PageToken, Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            sizes, returned, addresses =
                count = rows.len.i64() / 3
                for index in 0..<count |directory: mutable JournalIndex = JournalIndex{heads: {}, links: []}, unique: mutable darray[PageAddress] = [], sizes: mutable darray[i64] = []| -> (sizes, directory, unique):
                    code: i64 = |directory, unique, sizes|
                        page: PageAddress =
                            request = rows[3 * index]
                            raise ResidencyError.InvalidPage if request < 0 or request >= points.len / 2 or (index > 0 and request <= rows[3 * index - 3])
                            PageAddress{channel: points[2 * request], address: points[2 * request + 1]}
                        raise ResidencyError.InvalidPage if page.channel < 0 or page.address != rows[3 * index + 1]
                        bucket, head, slot = probe_reads(&directory, &unique, page)
                        size: i64 =
                            start: i64 = 0 if index == 0 else rows[3 * index - 1]
                            end = rows[3 * index + 2]
                            raise ResidencyError.InvalidSize if end < start
                            end - start
                        if slot < 0:
                            next = sizes.count.i64()
                            directory.links <- directory.links.push(head)
                            directory.heads <- directory.heads.put(bucket, next) can Global{Read,Write}
                            unique <- unique.push(page)
                            sizes <- sizes.push(size)
                            next
                        else:
                            raise ResidencyError.InvalidSize if sizes[slot] != size
                            slot
                    raise ResidencyError.InvalidPage if not PageToken.store(index.usize(), code)
            # A page cannot be absent and present in the same snapshot.
            # Only omitted requests need a lookup against the completed index.
            if rows.len / 3 < points.len / 2:
                _ =
                    for request in 0..<(points.len.i64() / 2) |row: mutable i64 = 0| -> row:
                        if row < rows.len and rows[row] == request:
                            row += 3
                        else:
                            missing = PageAddress{channel: points[2 * request], address: points[2 * request + 1]}
                            _, _, found = probe_reads(&returned, &addresses, missing)
                            raise ResidencyError.InvalidPage if missing.channel < 0 or found >= 0
            sizes

        enum Journal:
            Compact(codes: darray[i32])
            Wide(codes: darray[i64])

        def pack_journal(points: view[i64], sizes: view[i64], accesses: view[i64], wide: bool = false) -> Journal error[ResidencyError] can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            raise ResidencyError.InvalidPage if points.len % 2 != 0 or points.len / 2 != sizes.len or accesses.len % 2 != 0
            raise ResidencyError.TraceTooLong if accesses.len / 2 >= 1152921504606846975
            directory: JournalIndex =
                initial: JournalIndex =
                    reserved: mutable JournalIndex = JournalIndex{heads: {}, links: [0 for _ in sizes]}
                    reserved.heads <- reserved.heads.reserve(points.len)
                    reserved
                for index, _ in sizes.enumerate() |pages: mutable JournalIndex = initial| -> pages:
                    key, first, existing =
                        page = PageAddress{channel: points[2 * index], address: points[2 * index + 1]}
                        raise ResidencyError.InvalidPage if page.channel < 0 or page.address < 0
                        probe(&pages, points, page)
                    raise ResidencyError.InvalidPage if existing >= 0
                    pages.links[index] <- first
                    pages.heads <- pages.heads.put(key, index.i64()) can Global{Read,Write}
            can Trace with JournalTrace(&directory, points, accesses):
                # The largest page code and its complement both fit signed i32.
                if not wide and sizes.len <= 2147483648:
                    compact: darray[i32] = [(try Trace.token(index)).i32() for index in 0..<(accesses.len / 2)]
                    return Journal.Compact(compact)
                trace: darray[i64] = [try Trace.token(index) for index in 0..<(accesses.len / 2)]
                return Journal.Wide(trace)

    public:
        # Resolve journal points against this batch's size table. Negative
        # addresses in the access log encode writes by bitwise complement.
        def replay_points(points: view[i64], sizes: view[i64], accesses: view[i64], budgets: view[i64], misses: mutable view[i64], entries: i64) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            journal = try pack_journal(points, sizes, accesses) can Global{Read,Write}
            match journal:
                Journal.Compact(codes):
                    try replay_compact(sizes, codes[:], budgets, misses, entries)
                Journal.Wide(codes):
                    try replay(sizes, codes[:], budgets, misses, entries)

        def capture_compact(points: view[i64], sizes: view[i64], accesses: view[i64], output: mutable view[i32]) -> void error[ResidencyError] can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            raise ResidencyError.InvalidOutput if output.len != accesses.len / 2 or sizes.len > 2147483648
            try validate_sizes(sizes)
            journal = try pack_journal(points, sizes, accesses) can Global{Read,Write}
            match journal:
                Journal.Compact(codes):
                    output[0:codes.len] <- codes
                Journal.Wide(_):
                    raise ResidencyError.InvalidOutput

        def capture_points(points: view[i64], sizes: view[i64], accesses: view[i64], output: mutable view[i64]) -> void error[ResidencyError] can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            raise ResidencyError.InvalidOutput if output.len != accesses.len / 2
            try validate_sizes(sizes)
            journal = try pack_journal(points, sizes, accesses, true) can Global{Read,Write}
            match journal:
                Journal.Wide(codes):
                    output[0:codes.len] <- codes
                Journal.Compact(_):
                    raise ResidencyError.InvalidOutput

        effect Trace:
            def token(index: usize) -> i64 error[ResidencyError]

    private:
        # Dense slots refer to unique pages, even when requests repeat.
        struct JournalIndex:
            heads: mutable dict[u64, i64]
            links: mutable darray[i64]

        effect AddressRows:
            def address(slot: i64) -> PageAddress

        handler static JournalRows(points: view[i64]) for AddressRows:
            def address(slot: i64) -> PageAddress:
                PageAddress{channel: points[2 * slot], address: points[2 * slot + 1]}

        handler static ReadRows(pages: darray[PageAddress]&) for AddressRows:
            def address(slot: i64) -> PageAddress:
                pages[slot]

        def probe(directory: JournalIndex&, points: view[i64], page: PageAddress) -> (bucket: u64, head: i64, match_slot: i64) can[Abort.Panic]:
            can AddressRows with JournalRows(points):
                return probe_bucket(directory, page)

        def probe_reads(directory: JournalIndex&, pages: darray[PageAddress]&, page: PageAddress) -> (bucket: u64, head: i64, match_slot: i64) can[Abort.Panic]:
            can AddressRows with ReadRows(pages):
                return probe_bucket(directory, page)

        def probe_bucket(directory: JournalIndex&, page: PageAddress) -> (bucket: u64, head: i64, match_slot: i64) can[AddressRows, Abort.Panic]:
            key = PageResidency::hash(page)
            first: i64 = get directory.heads[key] else -1
            found: i64 =
                while slot >= 0 |slot: mutable i64 = first| -> slot:
                    break if PageResidency::same_address(AddressRows.address(slot), page)
                    slot <- directory.links[slot]
            (key, first, found)

        handler static JournalTrace(directory: JournalIndex&, points: view[i64], accesses: view[i64]) for Trace:
            def token(index: usize) -> i64 error[ResidencyError]:
                address = accesses[2 * index + 1]
                page: i64 =
                    _, _, slot =
                        target = PageAddress{channel: accesses[2 * index], address: address if address >= 0 else -(address + 1)}
                        probe(directory, points, target)
                    raise ResidencyError.InvalidPage if slot < 0
                    slot
                page if address >= 0 else -1 - page

    public:
        handler static CompactTrace(trace: view[i32]) for Trace:
            def token(index: usize) -> i64 error[ResidencyError]:
                trace[index].i64()

        handler static PackedTrace(trace: view[i64]) for Trace:
            def token(index: usize) -> i64 error[ResidencyError]:
                trace[index]

        # Inputs and output occupy disjoint storage. Each read is its page
        # index. A write is the bitwise complement of that index. Budgets
        # come in any order, and their misses in the same.
        def replay(sizes: view[i64], trace: view[i64], budgets: view[i64], misses: mutable view[i64], entries: i64 = 9223372036854775807) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic]:
            can Trace with PackedTrace(trace):
                return try replay_trace(sizes, trace.len, budgets, misses, entries)

        # Sign extension preserves complemented writes, including the last i32 page.
        def replay_compact(sizes: view[i64], trace: view[i32], budgets: view[i64], misses: mutable view[i64], entries: i64 = 9223372036854775807) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic]:
            can Trace with CompactTrace(trace):
                return try replay_trace(sizes, trace.len, budgets, misses, entries)

        # Resolve each access once. Publish only after every token validates.
        def replay_trace(sizes: view[i64], count: usize, budgets: view[i64], misses: mutable view[i64], entries: i64) -> i64 error[ResidencyError] can[Trace, Memory.Allocate, Abort.Panic]:
            try validate(sizes, budgets, misses.len.i64())
            # Each working array uses signed 64-bit byte offsets and a sentinel slot.
            raise ResidencyError.TraceTooLong if count >= 1152921504606846975
            raise ResidencyError.InvalidBudget if:
                budgets.len >= 1152921504606846975
                entries < 0
            steps: darray[i64] = rising(budgets)
            stops, reads =
                # Reverse positions make the most recent touches a prefix.
                # Only track ranks when the entry limit can bind.
                slots: i64 = count.i64() + 1
                ranks: i64 = slots if entries < sizes.len else 0
                for index in 0..<count |tree: mutable darray[i64] = [0 for _ in 0..<slots], counts: mutable darray[i64] = [0 for _ in 0..<ranks], last: mutable darray[i64] = [0 for _ in sizes], stops: mutable darray[i64] = [0 for _ in 0..<(budgets.len.i64() + 1)], reads: mutable i64 = 0| -> (stops, reads):
                    token = try Trace.token(index)
                    page: i64 = token if token >= 0 else -(token + 1)
                    raise ResidencyError.InvalidPage if page >= sizes.len
                    last[page] <- |tree, counts, stops, reads|
                        position: i64 = count.i64() - index.i64()
                        _ = |tree, counts, stops, reads|
                            before: i64 = last[page]
                            assert(before == 0 or position < before)
                            if token >= 0:
                                reads += 1
                                assert(before >= 0 and before < tree[0:tree.count].len)
                                end: i64 =
                                    if ranks > 0:
                                        assert(before >= 0 and before < counts[0:counts.count].len)
                                    if before == 0 or (ranks > 0 and prefix_sum(counts[0:counts.count], before) > entries):
                                        budgets.len.i64()
                                    else:
                                        smaller(steps[:], prefix_sum(tree[0:tree.count], before))
                                stops[end] <- stops[end] + 1
                            if ranks > 0:
                                assert(before >= 0 and before < counts[0:counts.count].len and position > 0 and position < counts[0:counts.count].len)
                                relocate(counts[0:counts.count], before, position, 1)
                            assert(before >= 0 and before < tree[0:tree.count].len and position > 0 and position < tree[0:tree.count].len)
                            relocate(tree[0:tree.count], before, position, sizes[page])
                        position
            # A read with stop j missed at every budget strictly below j.
            _ = |misses|
                missed: darray[i64] =
                    for offset in 0..<steps.count |missed: mutable darray[i64] = [0 for _ in steps], total: i64 = 0| -> missed:
                        total <- total + stops[steps.count - offset]
                        missed[steps.count - offset - 1] <- total
                misses[:] <- [missed[smaller(steps[:], budget)] for budget in budgets]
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

        def describe(output: mutable view[i64], first: i64, written: i64, history: History) -> void can[Abort.Panic]:
            requires first >= 0 and first + 7 <= output.len
            output[first] <- written
            output[first + 1] <- history.reads
            output[first + 2] <- history.last
            output[first + 3] <- history.second
            output[first + 4] <- history.third
            output[first + 5] <- history.fourth
            output[first + 6] <- written if history.reads == 0 else history.last

        def record(output: mutable view[i64], row: i64, written: i64, history: History, stop: i64, known: bool) -> void can[Abort.Panic]:
            requires row >= 0 and row < output.len.i64() / 9
            first: i64 = row * 9
            describe(output, first, written, history)
            output[first + 7] <- stop - output[first + 6]
            output[first + 8] <- 1 if known else 0

        def validate(written: view[i64], steps: view[i64], count: usize, end: i64) -> void error[ResidencyError] can[Residency::Trace, Abort.Panic]:
            raise ResidencyError.InvalidTime if steps.len != count or end < 0
            for index in 0..<count:
                page: i64 =
                    token = try Residency::Trace.token(index)
                    token if token >= 0 else -(token + 1)
                raise ResidencyError.InvalidPage if page >= written.len
                raise ResidencyError.InvalidTime if:
                    index > 0 and steps[index] < steps[index - 1]
                    steps[index] > end or written[page] < 0 or written[page] > steps[index]

        def extract(written: view[i64], steps: view[i64], count: usize, end: i64, output: mutable view[i64]) -> i64 error[ResidencyError] can[Residency::Trace, Abort.Panic, Memory.Allocate]:
            raise ResidencyError.InvalidOutput if output.len / 9 < count
            try validate(written, steps, count, end)
            histories, order, completed =
                for index in 0..<count |histories: mutable darray[History] = [empty() for _ in written], seen: mutable darray[bool] = [false for _ in written], order: mutable darray[i64] = [], completed: mutable i64 = 0, output| -> (histories, order, completed):
                    token = try Residency::Trace.token(index)
                    page: i64 = token if token >= 0 else -(token + 1)
                    histories[page] <- |seen, order, completed, output|
                        if not seen[page]:
                            seen[page] <- true
                            order.push(page)
                        elif token >= 0:
                            assert(completed >= 0 and completed < output.len.i64() / 9)
                            record(output, completed, written[page], histories[page], steps[index], true)
                            completed += 1
                        empty() if token < 0 else observed(histories[page], steps[index])
            for page in order |row: mutable i64 = completed, output| -> row:
                assert(row >= 0 and row < output.len.i64() / 9)
                record(output, row, written[page], histories[page], end, false)
                row += 1

    public:
        # Trace codes match Residency::replay. Disjoint output has room for
        # one row per touch. An initial read or a write starts an interval,
        # each later read closes one, and a rewrite replaces an open interval.
        def lessons(written: view[i64], steps: view[i64], trace: view[i64], end: i64, output: mutable view[i64]) -> i64 error[ResidencyError] can[Abort.Panic, Memory.Allocate]:
            can Residency::Trace with Residency::PackedTrace(trace):
                return try extract(written, steps, trace.len, end, output)

        def lessons_compact(written: view[i64], steps: view[i64], trace: view[i32], end: i64, output: mutable view[i64]) -> i64 error[ResidencyError] can[Abort.Panic, Memory.Allocate]:
            can Residency::Trace with Residency::CompactTrace(trace):
                return try extract(written, steps, trace.len, end, output)

# Finite-catalog simulation. Histories survive eviction. The dense resident
# list has one extra slot for an admission that needs an eviction decision.
extend Hindsight:
    public:
        struct Page:
            latest: mutable i64
            held: mutable bool

            private:
                history: mutable History

        struct Cache:
            pages: mutable darray[Page]
            slots: mutable darray[i64]
            count: mutable i64
            bytes: mutable i64
            misses: mutable i64

        def check_trace(written: view[i64], sizes: view[i64], steps: view[i64], trace: view[i64], budget: i64, entries: i64) -> void error[ResidencyError] can[Abort.Panic]:
            raise ResidencyError.InvalidBudget if entries < 0 or budget < 0
            raise ResidencyError.InvalidSize if sizes.len != written.len
            try Residency::validate_sizes(sizes)
            can Residency::Trace with Residency::PackedTrace(trace):
                try validate(written, steps, trace.len, 9223372036854775807)

        def candidate_capacity(total: i64, entries: i64) -> i64:
            requires total >= 0 and entries >= 0
            total if total <= entries else entries + 1

        def start(total: i64, entries: i64) -> Cache can[Memory.Allocate, Abort.Panic]:
            requires total >= 0 and entries >= 0
            capacity: i64 = candidate_capacity(total, entries)
            Cache{pages: [Page{history: empty(), latest: -1, held: false} for _ in 0..<total], slots: [0 for _ in 0..<capacity], count: 0, bytes: 0, misses: 0}

        # Use the same validated trace and sizes throughout a run. The
        # ordinal distinguishes equal-clock touches for stable eviction.
        def touch(cache: lmut Cache, sizes: view[i64], token: i64, step: i64, ordinal: i64) -> void can[Abort.Panic]:
            requires sizes.len == cache.pages.count and step >= 0 and ordinal >= 0
            page: i64 = token if token >= 0 else -(token + 1)
            if not cache.pages[page].held:
                cache.slots[cache.count] <- page
                cache.count += 1
                cache.bytes += sizes[page]
                if token >= 0:
                    cache.misses += 1
            cache.pages[page] <-
                history: History = empty() if token < 0 else observed(cache.pages[page].history, step)
                Page{history: history, latest: ordinal, held: true}

        def candidates(cache: Cache&, written: view[i64], output: mutable view[i64]) -> void can[Abort.Panic]:
            requires written.len == cache.pages.count and output.len / 7 >= cache.count
            for index, page in cache.slots[0:cache.count].enumerate() |output|:
                assert(index.i64() * 7 >= 0 and index.i64() * 7 + 7 <= output.len)
                describe(output, index.i64() * 7, written[page], cache.pages[page].history)

        # Consume one score per candidate. The policy is asked once even
        # when a large admission displaces several smaller pages.
        def trim(cache: mutable Cache, sizes: view[i64], scores: mutable view[f32], budget: i64, entries: i64) -> Cache error[ResidencyError] can[Abort.Panic]:
            requires sizes.len == cache.pages.count and budget >= 0 and entries >= 0
            raise ResidencyError.InvalidOutput if scores.len != cache.count
            raise ResidencyError.InvalidScore if any score in scores where score - score != 0.0
            while cache.bytes > budget or cache.count > entries |cache, scores| -> cache:
                victim: i64 =
                    for index, score in scores[0:cache.count].enumerate() |best: mutable i64 = 0| -> best:
                        if score > scores[best] or (score == scores[best] and cache.pages[cache.slots[index]].latest < cache.pages[cache.slots[best]].latest):
                            best <- index.i64()
                cache.bytes -= sizes[cache.slots[victim]]
                cache.pages[cache.slots[victim]].held <- false
                cache.count -= 1
                cache.slots[victim] <- cache.slots[cache.count]
                scores[victim] <- scores[cache.count]

extend Hindsight:
    private:
        # Skip clock gaps in logarithmic time, including a unit window.
        def decay(fade: f64, steps: i64) -> f64:
            requires steps >= 0
            while remaining > 0 |remaining: mutable i64 = steps, factor: mutable f64 = fade, result: mutable f64 = 1.0| -> result:
                if remaining % 2 == 1:
                    result *= factor
                factor *= factor
                remaining <- remaining / 2

    public:
        # On a validated trace, replace the candidate's per-touch miss flags
        # with policy choices. One means use the candidate, zero means recency.
        # Only completed steps influence the decision for a new step.
        def guard(sizes: view[i64], steps: view[i64], trace: view[i64], budget: i64, entries: i64, window: i64, flags: mutable view[u8]) -> void error[ResidencyError] can[Memory.Allocate, Abort.Panic]:
            requires trace.len == steps.len and flags.len == trace.len and entries >= 0 and budget >= 0
            raise ResidencyError.InvalidBudget if window < 1
            assert(sizes.len.i64() >= 0 and entries >= 0)
            fade: f64 = 1.0 - 1.0 / window.f64()
            for index, token in trace.enumerate() |cache: mutable Cache = start(sizes.len.i64(), entries), scores: mutable darray[f32] = [0.0 for _ in 0..<candidate_capacity(sizes.len.i64(), entries)], candidate: mutable f64 = 0.0, recent: mutable f64 = 0.0, pending: mutable i64 = 0, previous: mutable i64 = 0, flags|:
                if index > 0 and steps[index] > steps[index - 1]:
                    recent <- |candidate|
                        assert(steps[index] - steps[index - 1] - 1 >= 0)
                        skipped: f64 = decay(fade, steps[index] - steps[index - 1] - 1)
                        candidate <- (fade * candidate + pending.f64()) * skipped
                        (fade * recent + (cache.misses - previous).f64()) * skipped
                    previous <- cache.misses
                    pending <- 0
                pending += flags[index].i64()
                flags[index] <- 1 if candidate < recent else 0
                assert(sizes.len == cache.pages.count and steps[index] >= 0 and index.i64() >= 0)
                cache <- touch(cache, sizes, token, steps[index], index.i64())
                if cache.bytes > budget or cache.count > entries:
                    # Equal scores leave the exact last-touch ordinal as the tie break.
                    assert(sizes.len == cache.pages.count and budget >= 0 and entries >= 0)
                    cache <- try trim(cache, sizes, scores[0:cache.count], budget, entries)

# Replay §85.4 in two passes. Only owners still resident at the end need
# counters. A visit links to the next use of that page before eviction.
module ReadGroups:
    private:
        struct Owner:
            first: i64
            last: i64

        struct Visit:
            page: i64
            start: i64
            following: mutable i64

        struct Partner:
            page: i64
            count: mutable i64

        # The last visit of each live owner is its position in recency order.
        # Expire after a whole step so an early read cannot evict another
        # member of that same step before it has had a chance to move.
        def history(steps: view[i64], trace: view[i64], pages: i64, items: i64, together: i64) -> (owners: darray[Owner], visits: darray[Visit]) error[ResidencyError] can[Memory.Allocate, Abort.Panic]:
            for index, token in trace.enumerate() |owners: mutable darray[Owner] = [Owner{first: -1, last: -1} for _ in 0..<pages], visits: mutable darray[Visit] = [], start: mutable i64 = 0, live: mutable i64 = 0, oldest: mutable i64 = 0| -> (owners, visits):
                raise ResidencyError.InvalidTime if steps[index] < 0 or (index > 0 and steps[index] < steps[index - 1])
                raise ResidencyError.InvalidPage if (token if token >= 0 else -(token + 1)) >= pages
                if token >= 0 and visits.count.i64() - start < together and owners[token].last < start:
                    owners[token] <- |visits, live|
                        position: i64 = visits.count.i64()
                        if owners[token].last < 0:
                            live += 1
                            Owner{first: position, last: position}
                        else:
                            visits[owners[token].last].following <- position
                            Owner{first: owners[token].first, last: position}
                    visits <- visits.push(Visit{page: token, start: start, following: -1})
                if index + 1 == trace.len or steps[index + 1] != steps[index]:
                    while live > items |oldest, owners, live|:
                        live <- |owners|
                            page: i64 = visits[oldest].page
                            if owners[page].last == oldest:
                                owners[page] <- Owner{first: -1, last: -1}
                                live - 1
                            else:
                                live
                        oldest += 1
                    start <- visits.count.i64()

        # Move the best remaining partner to the front without disturbing
        # ties. Pruning establishes the new insertion order for later steps.
        def rank(counts: mutable view[Partner], limit: i64) -> void can[Abort.Panic]:
            requires limit >= 0 and limit <= counts.len
            for index in 0..<limit |counts|:
                best: i64 =
                    for candidate in (index + 1)..<counts.len.i64() |winner: mutable i64 = index| -> winner:
                        winner <- candidate if counts[candidate].count > counts[winner].count
                if best != index:
                    chosen: Partner = counts[best]
                    while cursor > index |counts, cursor: mutable i64 = best|:
                        counts[cursor] <- counts[cursor - 1]
                        cursor -= 1
                    counts[index] <- chosen

        def observed(counts: mutable darray[Partner], page: i64) -> darray[Partner] can[Memory.Allocate, Abort.Panic]:
            for index, partner in counts[:].enumerate():
                if partner.page == page:
                    counts[index].count += 1
                    return counts
            counts <- counts.push(Partner{page: page, count: 1})
            counts

        def admit(cache: lmut ResidentPages, page: PageAddress, size: usize, budget: ResidentBudget) -> void can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            span: PageSpan = PageSpan{first: 0, end: size}
            assert(span.end >= span.first and budget.bytes >= 0 and budget.entries >= 0)
            cache <- PageResidency::remember(cache, page, span, budget) can Global{Read,Write}

        def insert_peer(selected: mutable darray[i64], peer: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            return selected if any existing in selected[:] where existing == peer
            selected <- selected.push(peer)
            selected <-
                while index > 0 and selected[index - 1] > peer |index: mutable i64 = selected.count.i64() - 1, selected| -> selected:
                    selected[index] <- selected[index - 1]
                    selected[index - 1] <- peer
                    index -= 1
            selected

        def validate_rows(channels: view[i64], rows: view[i64], misses: view[i64], width: i64) -> void error[ResidencyError] can[Abort.Panic]:
            raise ResidencyError.InvalidBudget if width <= 0
            raise ResidencyError.InvalidOutput if rows.len.i64() % width != 0 or rows.len.i64() / width != channels.len
            raise ResidencyError.InvalidPage if any page in misses where page < 0 or page >= channels.len
            for page in misses:
                start: i64 = page * width
                raise ResidencyError.InvalidPage if any peer in rows[start:start + width] where peer < -1 or peer >= channels.len

    public:
        # Each output row has partners cells. Page codes are dense, and
        # -1 pads the row after its last qualifying partner.
        def replay(steps: view[i64], trace: view[i64], output: mutable view[i64], partners: i64, share: f64, least: i64, items: i64, together: i64) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic]:
            raise ResidencyError.InvalidBudget if partners <= 0 or least < 0 or items < 0 or together < 0 or not (share >= 0.0 and share <= 1.0)
            raise ResidencyError.InvalidOutput if output.len.i64() % partners != 0
            raise ResidencyError.InvalidTime if steps.len != trace.len
            owners, visits =
                pages: i64 = output.len.i64() / partners
                raise ResidencyError.TraceTooLong if trace.len > 0x7fffffffffffffff / 24 or pages > 0x7fffffffffffffff / 16
                try history(steps, trace, pages, items, together)
            for page, owner in owners[:].enumerate() |counts: mutable darray[Partner] = [], total: mutable i64 = 0, output| -> total:
                counts <- counts.clear()
                uses: i64 =
                    while position >= 0 |position: mutable i64 = owner.first, uses: mutable i64 = 0, counts| -> uses:
                        position <- |counts|
                            current: Visit = visits[position]
                            while member < visits.count and visits[member].start == current.start |member: mutable i64 = current.start, counts|:
                                counts <- observed(counts, visits[member].page) if visits[member].page != page
                                member += 1
                            current.following
                        if counts.count.i64() > 4 * partners:
                            assert(2 * partners >= 0 and 2 * partners <= counts[:].len)
                            rank(counts[:], 2 * partners)
                            counts <- counts.resize((2 * partners).usize())
                        uses += 1
                limit: i64 = partners if partners < counts.count else counts.count.i64()
                assert(limit >= 0 and limit <= counts[:].len)
                rank(counts[:], limit)
                for column in 0..<partners |output, total|:
                    eligible: bool = column < limit and counts[column].count >= least and counts[column].count.f64() >= share * uses.f64()
                    output[page.i64() * partners + column] <- counts[column].page if eligible else -1
                    total += 1 if eligible

        # A row describes one demand miss against a fixed residency snapshot.
        # Validate all inputs before publishing any row, including late misses.
        def prefetch(channels: view[i64], eligible: view[u8], rows: view[i64], misses: view[i64], output: mutable view[i64], width: i64) -> i64 error[ResidencyError] can[Abort.Panic]:
            try validate_rows(channels, rows, misses, width)
            raise ResidencyError.InvalidOutput if output.len.i64() % width != 0 or output.len.i64() / width != misses.len
            raise ResidencyError.InvalidSize if eligible.len != channels.len
            for index, page in misses.enumerate() |output, total: mutable i64 = 0| -> total:
                total <- |output|
                    used: i64 =
                        start: i64 = page * width
                        for peer in rows[start:start + width] |output, used: mutable i64 = 0| -> used:
                            if peer >= 0 and peer != page and eligible[peer] != 0 and channels[peer] == channels[page]:
                                if not (any previous in output[index.i64() * width:index.i64() * width + used] where previous == peer):
                                    output[index.i64() * width + used] <- peer
                                    used += 1
                    output[index.i64() * width + used:index.i64() * width + width] <- [-1 for _ in used..<width]
                    total + used

        # Dense page codes increase with address within each channel.
        # Fetch against pre-admission membership, then admit oldest first
        # and move the demanded page to the end, as in WorkingMemory.
        def replay_prefetch(channels: view[i64], sizes: view[i64], rows: view[i64], requests: view[i64], fetched: mutable view[i64], width: i64, budget: ResidentBudget) -> i64 error[ResidencyError] can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            raise ResidencyError.InvalidBudget if budget.bytes < 0 or budget.entries < 0
            raise ResidencyError.InvalidOutput if fetched.len != requests.len
            raise ResidencyError.InvalidSize if sizes.len != channels.len
            try Residency::validate_sizes(sizes)
            try validate_rows(channels, rows, requests, width)
            for index, page in requests.enumerate() |cache: mutable ResidentPages = PageResidency::empty(), peers: mutable darray[i64] = [], fetched, hits: mutable i64 = 0| -> hits:
                fetched[index] <- |cache, peers, hits|
                    demand: PageAddress = PageAddress{channel: channels[page], address: page}
                    if PageResidency::touch(cache, demand) is span:
                        hits += 1
                        0
                    else:
                        peers <- |peers|
                            start: i64 = page * width
                            peers.clear()
                            for peer in rows[start:start + width] |peers| -> peers:
                                if peer >= 0 and peer != page and channels[peer] == demand.channel:
                                    if PageResidency::locate(&cache, PageAddress{channel: demand.channel, address: peer}) < 0:
                                        peers <- insert_peer(peers, peer)
                        for peer in peers[:] |cache|:
                            cache <- admit(cache, PageAddress{channel: demand.channel, address: peer}, sizes[peer].usize(), budget) can Global{Read,Write}
                        cache <- admit(cache, demand, sizes[page].usize(), budget) can Global{Read,Write}
                        peers.count.i64() + 1
