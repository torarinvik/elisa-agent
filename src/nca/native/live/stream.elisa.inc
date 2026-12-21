# One private allocation per enabled route. An absent expert keeps the
# ordinary single-observation policy, with no continuation storage.
struct LiveStream:
    expert: usize?
    reviewed: bool
    mutable pending: bool
    mutable state: darray[u8]

extend Live:
    private:
        def stream_for(route: LiveRoute, columns: view[i64], streaming: view[StreamSupport], capacity: usize) -> LiveStream error[LiveError] can[Abort.Panic, Memory.Allocate]:
            requires columns.len / PackedExperts::Columns == streaming.len
            selected: usize? =
                for index, support in streaming.enumerate() |chosen: mutable usize? = null, joined: mutable usize = 0| -> chosen:
                    _ =
                        first = index * PackedExperts::Columns
                        continue if columns[first + 1] != route.input_type or columns[first + 2] != route.output_type
                    joined += 1
                    if support.enabled and capacity > 0:
                        chosen <- index
                    # Do not transfer a suspended computation between competing implementations.
                    raise LiveError.Configuration if joined > 1 and chosen != null
            LiveStream{expert: selected, reviewed: streaming[index].reviewed if selected is index else false, pending: false, state: [0 for _ in 0..<(capacity if selected != null else 0)]}

        def clear(bytes: mutable view[u8]) -> void can[Abort.Panic]:
            for index in 0..<bytes.len |bytes|:
                bytes[index] <- 0

        # All spans are borrowed for this call. Even an empty input has a
        # valid, disjoint address. Keep the symbol only until settlement.
        def chunk(path: cstr, entry: view[u8], state: mutable view[u8], output: mutable view[u8], more: mutable i64&, confidence: mutable f64&) -> i64 can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires state.len > 0 and output.len > 0
            implementation =
                library = get (ResidentLibraries::opened(path) can Global{Read,Write}) else return Failed
                get lookup_symbol(library, "nca_stream_v1") else return Failed
            empty: u8 = 0
            source: u8& = &entry[0] if entry.len > 0 else &empty
            implementation.call_as[fn(u8&, usize, mutable u8&, usize, mutable u8&, usize, mutable i64&, mutable f64&) -> i64](source, entry.len, &state[0], state.len, &output[0], output.len, more, confidence) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def streamed(expert: Expert, terms: LiveTerms, entry: view[u8], state: mutable view[u8], output: mutable view[u8]) -> (length: i64, pending: bool) can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return (0, false) if expert.cost > terms.budget
            more: mutable i64 = -1
            confidence: mutable f64 = -1.0
            count = chunk(expert.library, entry, state, output, more, confidence) can Global{Read,Write}
            valid = (ResidentLibraries::settled() can Global{Read,Write}) and count >= 0 and count.usize() <= output.len and (more == 0 or more == 1)
            if not valid or not (confidence >= 0.0 and confidence <= 1.0):
                clear(state)
                (Failed, false)
            elif confidence < terms.confidence:
                clear(state)
                (0, false)
            else:
                (count, more == 1)

    public:
        # Clear private route state between clients. The host owns the lifetime
        # of its channel store, which is independent of these continuations.
        def reset(loop: mutable LiveLoop) -> LiveLoop can[Abort.Panic]:
            clear(loop.carries[:])
            for index in 0..<loop.states.count |loop|:
                loop.states[index] <- 0
            for index in 0..<loop.streams.count |loop| -> loop:
                loop.streams[index].pending <- false
                clear(loop.streams[index].state[:])

    private:
        def proposed(path: cstr, state: mutable view[u8], expected: u64) -> i64 can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires state.len > 0
            implementation =
                library = get (ResidentLibraries::opened(path) can Global{Read,Write}) else return -1
                get lookup_symbol(library, "nca_review_v1") else return -1
            implementation.call_as[fn(mutable u8&, usize, u64, i64, i64) -> i64](&state[0], state.len, expected, 1, 1) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

    public:
        # Trusted single writer only. The private copy protects a suspended
        # stream even if a rejected expert call has already changed its bytes.
        def review(loop: mutable LiveLoop&, place: usize, expected: u64, fresh: bool, retained: bool) -> i64 can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return -1 if:
                not fresh or not retained or expected == 0 or expected >= 0x7fffffffffffffff
                place >= loop.streams.count or not loop.streams[place].reviewed
            return 0 if loop.streams[place].pending
            copy: mutable darray[u8] = darray[u8](loop.streams[place].state[:])
            revision: i64 = |copy|
                index = get loop.streams[place].expert else return -1
                catch PackedExperts::unpacked(loop.table.paths[:], loop.table.columns[:]):
                    experts:
                        proposed(experts[index].library, copy[:], expected) can Global{Read,Write}
                    error failure:
                        return -1
            return -1 if not (ResidentLibraries::settled() can Global{Read,Write})
            return 0 if revision == 0
            return -1 if revision != expected.i64() + 1
            loop.streams[place].state <- copy
            revision
