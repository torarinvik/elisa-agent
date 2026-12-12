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
        def pack_nested(layout: view[Part], items: view[u8], lengths: view[i64], stride: i64, output: mutable view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires stride > 0
            for part in layout |parents: mutable darray[i64] = [], row: mutable i64 = 0, cursor: mutable i64 = 0, output| -> cursor:
                match part:
                    Part.Open(count):
                        cursor <- |parents, output|
                            first: i64 = cursor + (8 if parents.count > 0 else 0)
                            write_word(count, output, first)
                            parents.push(first)
                            first + 8
                    Part.Leaf(_, _):
                        cursor <- |output, row|
                            size: i64 = lengths[row]
                            write_word(size, output, cursor)
                            _ = |output|
                                first: i64 = row * stride
                                for index, byte in items[first:first + size].enumerate() |output|:
                                    output[cursor + 8 + index.i64()] <- byte
                            row += 1
                            cursor + 8 + size
                    Part.Close:
                        first: i64 = parents.pop()
                        write_word(cursor - first, output, first - 8) if parents.count > 0

extend Native:
    public:
        def prepare_nested_map(contracts: GraphContracts, source: view[i64], target: view[i64], episode: GraphEpisode, witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            depth, graph =
                nested: MapWitness::NestedBody =
                    widths: darray[i64] = try GraphTape::binding_widths(contracts)
                    try MapWitness::nested_body(witness, source, target, widths[0:widths.count], episode.tape_cells)
                graph: darray[i64] =
                    given: PortType = PortType{handle: 0, tokens: [token for token in source[nested.depth:source.len]]}
                    try prepare_typed_graph(contracts, [given], episode, target[nested.depth:target.len], nested.witness[0:nested.witness.count])
                (nested.depth, graph)
            for word in graph |program: mutable darray[i64] = [depth]| -> program:
                program.push(word)

        def run_nested_map(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], scratch: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if program.len < 5 or program[0] < 2 or program[1] != 1 or program[2] < 0 or program[3] <= 0 or program[4] <= 0
            raise EpisodeError.InvalidContract if not (confidence >= 0.0 and confidence <= 1.0)
            layout: PackedSequence::Layout = try PackedSequence::shape(payload, program[0])
            mapped: MappedLeaves = |scratch|
                calls: darray[GraphCall] = try packed_calls(paths, columns)
                episode: GraphEpisode = GraphEpisode{target: 0, budget: program[2], capacity: program[3], intermediate_capacity: program[4], confidence: confidence, tape_cells: 0}
                codes: view[i64] = program[5:program.len]
                cost, applications, ports = try tape_statistics(codes, calls[0:calls.count], 1, episode.budget)
                bytes, ends =
                    affordable: bool =
                        limit: i64 = 0 if cost < 0 else episode.budget / cost if cost > 0 else payload.len.i64()
                        layout.leaves <= limit
                    if affordable:
                        fits: bool =
                            overhead: i64 = payload.len.i64() - layout.leaf_bytes
                            overhead <= output.len.i64() and layout.leaves <= (output.len.i64() - overhead) / episode.capacity
                        if fits:
                            PackedSequence::gather(layout.parts[0:layout.parts.count], payload)
                        else:
                            raise EpisodeError.ResourceLimit
                    else:
                        return SequenceOutcome{spent: 0, attempts: 0, written: 0}
                try map_leaves(codes, calls[0:calls.count], cost, applications, ports, episode, bytes[0:bytes.count], ends[0:ends.count], scratch)
            written: i64 =
                if mapped.outcome.accepted == layout.leaves:
                    PackedSequence::pack_nested(layout.parts[0:layout.parts.count], mapped.bytes[0:mapped.bytes.count], mapped.lengths[0:mapped.lengths.count], program[3], output)
                else:
                    0
            SequenceOutcome{spent: mapped.outcome.spent, attempts: mapped.outcome.attempts, written: written}
