extend PackedSequence:
    private:
        struct Frame:
            limit: i64
            remaining: mutable i64

    public:
        enum Part:
            Open(count: i64)
            Leaf(first: i64, limit: i64)
            Close

        struct Layout:
            parts: darray[Part]
            leaves: i64
            leaf_bytes: i64

        def shape(payload: view[u8], depth: i64) -> Layout error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            requires depth > 0
            count: i64 = try length_word(payload, 0)
            raise EpisodeError.InvalidObservation if count > (payload.len.i64() - 8) / 9
            while frames.count > 0 |frames: mutable darray[Frame] = [Frame{limit: payload.len.i64(), remaining: count}], cursor: mutable i64 = 8, parts: mutable darray[Part] = [Part.Open(count)], leaves: mutable i64 = 0, leaf_bytes: mutable i64 = 0| -> Layout{parts: parts, leaves: leaves, leaf_bytes: leaf_bytes}:
                parent: i64 = frames.count.i64() - 1
                if frames[parent].remaining == 0:
                    raise EpisodeError.InvalidObservation if cursor != frames[parent].limit
                    _ = frames.pop()
                    parts.push(Part.Close)
                else:
                    cursor <- |frames, parts, leaves, leaf_bytes|
                        size: i64 =
                            room: i64 = frames[parent].limit - cursor
                            raise EpisodeError.InvalidObservation if room < 9
                            size: i64 = try length_word(payload, cursor)
                            if size > 0 and size <= room - 8:
                                size
                            else:
                                raise EpisodeError.InvalidObservation
                        first: i64 = cursor + 8
                        limit: i64 = first + size
                        frames[parent].remaining -= 1
                        if frames.count.i64() == depth:
                            parts.push(Part.Leaf(first, limit))
                            leaves += 1
                            leaf_bytes += size
                            limit
                        else:
                            raise EpisodeError.InvalidObservation if size < 8
                            _ = |parts, frames|
                                count: i64 = try length_word(payload, first)
                                raise EpisodeError.InvalidObservation if count > (size - 8) / 9
                                parts.push(Part.Open(count))
                                frames.push(Frame{limit: limit, remaining: count})
                            first + 8

        def gather(layout: view[Part], payload: view[u8]) -> (bytes: darray[u8], ends: darray[i64]) can[Memory.Allocate, Abort.Panic]:
            for part in layout |bytes: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> (bytes, ends):
                if part is Part.Leaf(first, limit):
                    bytes.extend(payload[first:limit])
                    ends.push(bytes.count.i64())

        # Each close fills the length word reserved by its opening event.
        def pack_nested(layout: view[Part], items: view[u8], lengths: view[i64], stride: i64, output: mutable view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            requires stride > 0
            for part in layout |parents: mutable darray[i64] = [], row: mutable i64 = 0, cursor: mutable i64 = 0, output| -> cursor:
                match part:
                    Part.Open(count):
                        cursor <- |parents, output|
                            first: i64 = cursor + (8 if parents.count > 0 else 0)
                            try place_word(count, output, first)
                            parents.push(first)
                            first + 8
                    Part.Leaf(_, _):
                        cursor <- |output, row|
                            size: i64 = lengths[row]
                            try place_word(size, output, cursor)
                            _ = |output|
                                first: i64 = row * stride
                                for index, byte in items[first:first + size].enumerate() |output|:
                                    output[cursor + 8 + index.i64()] <- byte
                            row += 1
                            cursor + 8 + size
                    Part.Close:
                        first: i64 = parents.pop()
                        if parents.count > 0:
                            try place_word(cursor - first, output, first - 8)

extend Native:
    public:
        def prepare_nested_map(contracts: GraphContracts, source: view[i64], target: view[i64], episode: GraphEpisode, witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            depth, graph = try compile_nested_leaf(contracts, source, target, episode, witness)
            raise EpisodeError.UnsupportedWitness if depth < 2
            for word in graph |program: mutable darray[i64] = [depth]| -> program:
                program.push(word)

        def prepare_nested_computed_map(contracts: GraphContracts, givens: darray[PortType], element: PortType, sequence: PortType, source_capacity: i64, episode: GraphEpisode, target: view[i64], witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if source_capacity <= 0
            source, depth, body =
                sequence_tokens: view[i64] = sequence.tokens[0:sequence.tokens.count]
                branches: MapWitness::Branches =
                    widths: darray[i64] = try GraphTape::binding_widths(contracts)
                    try MapWitness::split(witness, sequence_tokens, element.tokens[0:element.tokens.count], widths[0:widths.count], episode.tape_cells, true)
                depth, body = try compile_nested_leaf(contracts, element.tokens[0:element.tokens.count], target, episode, branches.body[0:branches.body.count])
                stage: GraphEpisode = source_episode(episode, sequence.handle, source_capacity)
                (try prepare_typed_graph(contracts, givens, stage, sequence_tokens, branches.source[0:branches.source.count]), depth + 1, body)
            pack_map(source, body, depth)

        def prepare_inner_computed_map(contracts: GraphContracts, outer: view[i64], element: PortType, sequence: PortType, source_capacity: i64, inner_capacity: i64, episode: GraphEpisode, target: view[i64], witness: view[i64], nested: bool) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if source_capacity < 8 or inner_capacity < 8 or outer.len < 2
            computed: darray[i64] =
                givens, body =
                    body: darray[i64] =
                        widths: darray[i64] = try GraphTape::binding_widths(contracts)
                        try MapWitness::body(witness, outer, outer[1:outer.len], widths[0:widths.count], episode.tape_cells, true)
                    givens: darray[PortType] = [PortType{handle: 0, tokens: [token for token in outer[1:outer.len]]}]
                    (givens, body)
                if nested:
                    try prepare_nested_computed_map(contracts, givens, element, sequence, source_capacity, episode, target, body[0:body.count])
                else:
                    try prepare_typed_computed_map(contracts, givens, element, sequence, source_capacity, episode, target, body[0:body.count])
            for word in computed |program: mutable darray[i64] = [inner_capacity]| -> program:
                program.push(word)

        def run_inner_computed_map(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], scratch: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if:
                program.len < 10 or program[0] < 8 or program[2] != 1
                not (confidence >= 0.0 and confidence <= 1.0)
            calls: darray[GraphCall] = try packed_calls(paths, columns)
            computed: view[i64] = program[1:program.len]
            checked: CheckedMap = try check_computed(computed, calls[0:calls.count])
            layout: PackedSequence::Layout = try PackedSequence::shape(payload, 1)
            capacity: i64 = program[0]
            raise EpisodeError.ResourceLimit if output.len < 8 or layout.leaves > (output.len.i64() - 8) / 8 or layout.leaves > (output.len.i64() - 8 - 8 * layout.leaves) / capacity
            if layout.leaves == 0:
                try emit_empty_sequence(output)
                return SequenceOutcome{spent: 0, attempts: 0, written: 8}
            loaded: mutable darray[BoundStep?] = [null for _ in calls]
            catch run_inner_branches(computed, checked, calls[0:calls.count], loaded[0:loaded.count], layout, capacity, confidence, payload, scratch, output) can Global{Read,Write}:
                outcome:
                    raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
                    outcome
                error failure:
                    _ = settled() can Global{Read,Write}
                    raise failure

        def run_nested_map(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], scratch: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if:
                program.len < 5 or program[0] < 2 or program[1] != 1 or program[2] < 0 or program[3] <= 0 or program[4] <= 0
                not (confidence >= 0.0 and confidence <= 1.0)
            calls: darray[GraphCall] = try packed_calls(paths, columns)
            cost, applications, ports = try tape_statistics(program[5:program.len], calls[0:calls.count], 1, program[2])
            loaded: mutable darray[BoundStep?] = []
            try apply_nested(program[0], program[1:program.len], calls[0:calls.count], loaded[0:0], program[2], cost, applications, ports, confidence, payload, scratch, output) can Global{Read,Write}

    private:
        def run_inner_branches(computed: view[i64], checked: CheckedMap, calls: view[GraphCall], loaded: mutable view[BoundStep?], layout: PackedSequence::Layout, capacity: i64, confidence: f64, payload: view[u8], scratch: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            budget: i64 = computed[2]
            sequence: mutable darray[u8] = [0 for _ in 0..<computed[3]]
            try PackedSequence::place_word(layout.leaves, output, 0)
            for part in layout.parts |sequence, scratch, output, loaded, spent: mutable i64 = 0, attempts: mutable i64 = 0, complete: mutable bool = true, cursor: mutable i64 = 8| -> SequenceOutcome{spent: spent, attempts: attempts, written: cursor if complete else 0}:
                if part is PackedSequence::Part.Leaf(first, limit):
                    if checked.source_price.cost < 0 or checked.source_price.cost > budget - spent:
                        complete <- false
                        break
                    cursor, spent, attempts, complete <- |sequence, scratch, output, loaded|
                        result: SequenceOutcome = |sequence, scratch, output, loaded|
                            ends: i64[1] = [limit - first]
                            try apply_computed(computed, checked, calls, loaded, budget - spent, confidence, payload[first:limit], ends[0:1], scratch, sequence[0:sequence.count], output[cursor + 8:cursor + 8 + capacity]) can Global{Read,Write}
                        next: i64 =
                            if result.written > 0:
                                try PackedSequence::place_word(result.written, output, cursor)
                                cursor + 8 + result.written
                            else:
                                cursor
                        (next, spent + result.spent, attempts + result.attempts, complete and result.written > 0)

        def compile_nested_leaf(contracts: GraphContracts, source: view[i64], target: view[i64], episode: GraphEpisode, witness: view[i64]) -> (depth: i64, program: darray[i64]) error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            nested: MapWitness::NestedBody =
                widths: darray[i64] = try GraphTape::binding_widths(contracts)
                try MapWitness::nested_body(witness, source, target, widths[0:widths.count], episode.tape_cells)
            graph: darray[i64] =
                givens: darray[PortType] = [PortType{handle: 0, tokens: [token for token in source[nested.depth:source.len]]}]
                try prepare_typed_graph(contracts, givens, episode, target[nested.depth:target.len], nested.witness[0:nested.witness.count])
            (nested.depth, graph)

        def apply_nested(depth: i64, program: view[i64], calls: view[GraphCall], loaded: mutable view[BoundStep?], budget: i64, cost: i64, applications: i64, ports: i64, confidence: f64, payload: view[u8], scratch: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if depth <= 0 or program.len < 4
            capacity: i64 = program[2]
            raise EpisodeError.InvalidContract if capacity <= 0
            layout: PackedSequence::Layout = try PackedSequence::shape(payload, depth)
            mapped: MappedLeaves = |scratch, loaded|
                episode: GraphEpisode = GraphEpisode{target: 0, budget: budget, capacity: capacity, intermediate_capacity: program[3], confidence: confidence, tape_cells: 0}
                bytes, ends =
                    affordable: bool =
                        limit: i64 = 0 if cost < 0 else budget / cost if cost > 0 else payload.len.i64()
                        layout.leaves <= limit
                    if affordable:
                        fits: bool =
                            overhead: i64 = payload.len.i64() - layout.leaf_bytes
                            overhead <= output.len.i64() and layout.leaves <= (output.len.i64() - overhead) / capacity
                        if fits:
                            PackedSequence::gather(layout.parts[0:layout.parts.count], payload)
                        else:
                            raise EpisodeError.ResourceLimit
                    else:
                        return SequenceOutcome{spent: 0, attempts: 0, written: 0}
                raise EpisodeError.ResourceLimit if ends.count.i64() > 9223372036854775807 / capacity
                try map_leaves(program[4:program.len], calls, loaded, cost, applications, ports, episode, bytes[0:bytes.count], ends[0:ends.count], scratch) can Global{Read,Write}
            written: i64 =
                if mapped.outcome.accepted == layout.leaves:
                    try PackedSequence::pack_nested(layout.parts[0:layout.parts.count], mapped.bytes[0:mapped.bytes.count], mapped.lengths[0:mapped.lengths.count], capacity, output)
                else:
                    0
            SequenceOutcome{spent: mapped.outcome.spent, attempts: mapped.outcome.attempts, written: written}
