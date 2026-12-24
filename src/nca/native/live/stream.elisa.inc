# One private allocation per enabled route. An absent expert keeps the
# ordinary single-observation policy, with no continuation storage.
struct StreamParameters:
    mutable first: darray[f64]
    mutable second: darray[f64]
    mutable alternate: bool
    mutable rollback: bool
    mutable revision: u64

struct LiveStream:
    fitted: bool
    mutable parameters: StreamParameters
    expert: usize?
    reviewed: bool
    mutable pending: bool
    mutable state: darray[u8]

extend Live:
    public:
        # A stream's parameters before any proposal is installed.
        def initial_parameters() -> StreamParameters:
            StreamParameters{first: [], second: [], alternate: false, rollback: false, revision: 1}

    private:
        def stream_for(route: LiveRoute, columns: view[i64], streaming: view[StreamSupport], capacity: usize, place: usize) -> LiveStream error[LoopError] can[Abort.Panic, Memory.Allocate]:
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
                    raise LoopError.Competing(place) if joined > 1 and chosen != null
            LiveStream{expert: selected, parameters: initial_parameters(), fitted: streaming[index].fitted if selected is index else false, reviewed: streaming[index].reviewed if selected is index else false, pending: false, state: [0 for _ in 0..<(capacity if selected != null else 0)]}

        def clear(bytes: mutable view[u8]) -> void can[Abort.Panic]:
            for index in 0..<bytes.len |bytes|:
                bytes[index] <- 0

        # All spans are borrowed for this call. Even an empty input has a
        # valid, disjoint address. Keep the symbol only until settlement.
        def chunk(path: cstr, parameters: view[f64], entry: view[u8], state: mutable view[u8], output: mutable view[u8], more: mutable i64&, confidence: mutable f64&) -> i64 can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires state.len > 0 and output.len > 0
            implementation =
                library = get (ResidentLibraries::opened(path) can Global{Read,Write}) else return Failed
                if parameters.len > 0:
                    get LibraryHandles::symbol(library, "nca_stream_f64_v1") else return Failed
                else:
                    get LibraryHandles::symbol(library, "nca_stream_v1") else return Failed
            empty: u8 = 0
            source: u8& = &entry[0] if entry.len > 0 else &empty
            if parameters.len > 0:
                return implementation.call_as[fn(f64&, usize, u8&, usize, mutable u8&, usize, mutable u8&, usize, mutable i64&, mutable f64&) -> i64](&parameters[0], parameters.len, source, entry.len, &state[0], state.len, &output[0], output.len, more, confidence) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
            implementation.call_as[fn(u8&, usize, mutable u8&, usize, mutable u8&, usize, mutable i64&, mutable f64&) -> i64](source, entry.len, &state[0], state.len, &output[0], output.len, more, confidence) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def streamed(expert: Experts::Expert, terms: LoopTerms, slots: StreamParameters&, entry: view[u8], state: mutable view[u8], output: mutable view[u8]) -> (length: i64, pending: bool) can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return (0, false) if expert.cost > terms.budget
            more: mutable i64 = -1
            confidence: mutable f64 = -1.0
            count = chunk(expert.library, slots.second[:] if slots.alternate else slots.first[:], entry, state, output, more, confidence) can Global{Read,Write}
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
                loop.streams[index].parameters <- initial_parameters()
                loop.streams[index].pending <- false
                clear(loop.streams[index].state[:])

    private:
        def proposed(path: cstr, state: mutable view[u8], expected: u64) -> i64 can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires state.len > 0
            implementation =
                library = get (ResidentLibraries::opened(path) can Global{Read,Write}) else return -1
                get LibraryHandles::symbol(library, "nca_review_v1") else return -1
            implementation.call_as[fn(mutable u8&, usize, u64, i64, i64) -> i64](&state[0], state.len, expected, 1, 1) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

    public:
        # Trusted single writer only. The private copy protects a suspended
        # stream even if a rejected expert call has already changed its bytes.
        def review(loop: mutable LiveLoop&, place: usize, expected: u64, fresh: bool, retained: bool) -> Reviewed can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Reviewed.Refused if:
                not fresh or not retained or expected == 0 or expected >= 0x7fffffffffffffff
                place >= loop.streams.count or not loop.streams[place].reviewed
            return Reviewed.Waiting if loop.streams[place].pending
            loop.streams[place].state <-
                copy: mutable darray[u8] = darray[u8](loop.streams[place].state[:])
                _ = |copy|
                    revision: i64 = |copy|
                        index = get loop.streams[place].expert else return Reviewed.Refused
                        catch PackedExperts::unpacked(loop.table.paths[:], loop.table.columns[:]):
                            experts:
                                proposed(experts[index].library, copy[:], expected) can Global{Read,Write}
                            error failure:
                                return Reviewed.Refused
                    return Reviewed.Refused if not (ResidentLibraries::settled() can Global{Read,Write})
                    return Reviewed.Waiting if revision == 0
                    return Reviewed.Refused if revision != expected.i64() + 1
                copy
            Reviewed.Installed(expected + 1)

    private:
        def accepted(path: cstr, state: view[u8], parameters: view[f64]) -> i64 can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires state.len > 0
            implementation =
                library = get (ResidentLibraries::opened(path) can Global{Read,Write}) else return -1
                get LibraryHandles::symbol(library, "nca_accept_f64_v1") else return -1
            empty: f64 = 0.0
            source: f64& = &parameters[0] if parameters.len > 0 else &empty
            implementation.call_as[fn(f64&, usize, u8&, usize) -> i64](source, parameters.len, &state[0], state.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

    public:
        # An empty proposal requests the immediately preceding version.
        def install(loop: mutable LiveLoop&, place: usize, expected: u64, fresh: bool, retained: bool, proposal: view[f64]) -> Reviewed can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Reviewed.Refused if:
                not fresh or not retained or expected >= 0x7fffffffffffffff
                place >= loop.streams.count or not loop.streams[place].fitted or loop.streams[place].reviewed
                loop.streams[place].parameters.revision != expected
                proposal.len == 0 and not loop.streams[place].parameters.rollback
            return Reviewed.Waiting if loop.streams[place].pending
            _ =
                result: i64 =
                    index = get loop.streams[place].expert else return Reviewed.Refused
                    catch PackedExperts::unpacked(loop.table.paths[:], loop.table.columns[:]):
                        experts:
                            accepted(experts[index].library, loop.streams[place].state[:], proposal) can Global{Read,Write}
                        error failure:
                            return Reviewed.Refused
                return Reviewed.Refused if not (ResidentLibraries::settled() can Global{Read,Write})
                return Reviewed.Waiting if result == 0
                return Reviewed.Refused if result != 1
            if proposal.len > 0:
                if loop.streams[place].parameters.alternate:
                    loop.streams[place].parameters.first <- darray[f64](proposal)
                else:
                    loop.streams[place].parameters.second <- darray[f64](proposal)
            loop.streams[place].parameters.alternate <- not loop.streams[place].parameters.alternate
            loop.streams[place].parameters.rollback <- proposal.len > 0
            loop.streams[place].parameters.revision <- expected + 1
            Reviewed.Installed(expected + 1)
