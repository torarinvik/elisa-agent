struct ChannelState:
    retention: i64
    pending: bool
    encoded: view[u8]

struct WorkingRead:
    clock: i64
    channels: darray[ChannelState]

struct PageReadResult:
    clock: i64
    rows: i64
    bytes: i64

struct CachedPageReadResult:
    clock: i64
    rows: i64
    bytes: i64
    hits: i64
    fetches: i64

struct ResidentBudget:
    bytes: i64
    entries: i64

struct PageAddress:
    channel: i64
    address: i64

struct PageSpan:
    first: usize
    end: usize

struct ResidentPage:
    address: PageAddress
    span: PageSpan
    earlier: mutable i64
    later: mutable i64
    collision: mutable i64

struct ResidentPages:
    index: mutable dict[u64, i64]
    pages: mutable darray[ResidentPage]
    vacant: mutable darray[i64]
    oldest: mutable i64
    newest: mutable i64
    bytes: mutable usize

# An index entry names a bucket; occupants still compare both address fields.
# Page spans point into the immutable prefix of the batch's staged output.
module PageResidency:
    public:
        def same_address(left: PageAddress, right: PageAddress) -> bool:
            left.channel == right.channel and left.address == right.address

        def hash(address: PageAddress) -> u64:
            ctx_hash_u64(address.channel.u64()) ^ address.address.u64()

    private:
        def unlink(cache: lmut ResidentPages, slot: i64) -> void can[Abort.Panic]:
            requires slot >= 0 and slot < cache.pages.count
            earlier: i64 = cache.pages[slot].earlier
            later: i64 = cache.pages[slot].later
            if earlier < 0:
                cache.oldest <- later
            else:
                cache.pages[earlier].later <- later
            if later < 0:
                cache.newest <- earlier
            else:
                cache.pages[later].earlier <- earlier

        def append_recent(cache: lmut ResidentPages, slot: i64) -> void can[Abort.Panic]:
            requires slot >= 0 and slot < cache.pages.count
            cache.pages[slot].earlier <- cache.newest
            cache.pages[slot].later <- -1
            if cache.newest < 0:
                cache.oldest <- slot
            else:
                cache.pages[cache.newest].later <- slot
            cache.newest <- slot

        def detach_bucket(cache: lmut ResidentPages, slot: i64, address: PageAddress, collision: i64) -> void can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            key: u64 = hash(address)
            first: i64 = get cache.index[key] else -1
            if first == slot:
                if collision < 0:
                    cache.index <- cache.index.remove(key) can Global{Read,Write}
                else:
                    cache.index <- cache.index.put(key, collision) can Global{Read,Write}
            else:
                for _ in 0..<cache.pages.count |previous: mutable i64 = first, cache|:
                    break if previous < 0
                    if cache.pages[previous].collision == slot:
                        cache.pages[previous].collision <- collision
                        break
                    previous <- cache.pages[previous].collision

        def evict(cache: lmut ResidentPages) -> void can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            requires cache.oldest >= 0
            slot: i64 = cache.oldest
            page: ResidentPage = cache.pages[slot]
            assert(slot >= 0 and slot < cache.pages.count)
            cache <- unlink(cache, slot)
            cache.vacant <- cache.vacant.push(slot)
            cache.bytes -= page.span.end - page.span.first
            cache <- detach_bucket(cache, slot, page.address, page.collision) can Global{Read,Write}

    public:
        def empty() -> ResidentPages:
            ResidentPages{index: {}, pages: [], vacant: [], oldest: -1, newest: -1, bytes: 0}

        # Membership checks while planning a batch must not promote a page.
        def locate(cache: ResidentPages&, page: PageAddress) -> i64 can[Abort.Panic]:
            while slot >= 0 |slot: mutable i64 = get cache.index[hash(page)] else -1|:
                if same_address(cache.pages[slot].address, page):
                    return slot
                slot <- cache.pages[slot].collision
            -1

        def touch(cache: lmut ResidentPages, page: PageAddress) -> PageSpan? can[Abort.Panic]:
            slot: i64 = locate(cache, page)
            return null if slot < 0
            if slot != cache.newest:
                assert(slot >= 0 and slot < cache.pages.count)
                cache <- unlink(cache, slot)
                assert(slot >= 0 and slot < cache.pages.count)
                cache <- append_recent(cache, slot)
            cache.pages[slot].span

        def remember(cache: lmut ResidentPages, address: PageAddress, span: PageSpan, limit: ResidentBudget) -> void can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            requires limit.bytes >= 0 and limit.entries >= 0
            # A span that ends before it starts holds no bytes to keep.
            return if limit.entries == 0 or span.end < span.first
            cache.bytes <- |cache|
                size: usize = span.end - span.first
                while cache.oldest >= 0 and (size > limit.bytes.usize() - cache.bytes or cache.pages.count - cache.vacant.count >= limit.entries.usize()) |cache|:
                    cache <- evict(cache) can Global{Read,Write}
                cache.bytes + size if size <= limit.bytes.usize() else cache.bytes
            return if span.end - span.first > limit.bytes.usize()
            can Global{Read,Write}:
                key: u64 = hash(address)
                slot: i64 = |cache|
                    page: ResidentPage = ResidentPage{address: address, span: span, earlier: -1, later: -1, collision: get cache.index[key] else -1}
                    if cache.vacant.count == 0:
                        cache.pages <- cache.pages.push(page) can Global{Read,Write}
                        cache.pages.count.i64() - 1
                    else:
                        slot: i64 = cache.vacant.pop() can Global{Read,Write}
                        cache.pages[slot] <- page
                        slot
                assert(slot >= 0 and slot < cache.pages.count)
                cache <- append_recent(cache, slot)
                cache.index <- cache.index.put(key, slot) can Global{Read,Write}

        def reuse(payload: mutable darray[u8], span: PageSpan, capacity: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires span.end >= span.first and span.end <= payload.count
            requires span.end - span.first <= capacity - payload.count
            length: usize = span.end - span.first
            if length == 0:
                payload
            else:
                _ = |payload|
                    first: usize = payload.count
                    payload.resize(first + length)
                    # The source ends at or before the old length. Both addresses
                    # are taken after resize, so neither can be invalidated.
                    memcpy((&payload[first]).cast[mutable void&], (&payload[span.first]).cast[void&], length) can Unsafe.Alias
                payload
