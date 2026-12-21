# A sequence is an eight-byte little-endian count followed by one
# eight-byte length and a nonempty byte span per element. A nested
# sequence can occupy a span without changing this framing.
module PackedSequence:
    public:
        struct Batch:
            bytes: darray[u8]
            ends: darray[i64]
            affordable: bool

        def length_word(payload: view[u8], offset: i64) -> i64 error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidObservation if:
                offset < 0 or offset > payload.len.i64() - 8
                payload[offset + 7] >= 128
            for byte in 0..<8 |word: mutable i64 = 0| -> word:
                word <- word | (payload[offset + byte].i64() << (8 * byte))

        def unpack(payload: view[u8], capacity: i64, item_capacity: i64, affordable: i64) -> Batch error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            requires capacity >= 0 and item_capacity > 0 and affordable >= 0
            cursor, bytes, ends, fits =
                count: i64 = try length_word(payload, 0)
                raise EpisodeError.InvalidObservation if count > (payload.len.i64() - 8) / 9
                fits: bool = count <= affordable
                if fits:
                    raise EpisodeError.ResourceLimit if:
                        capacity < 8 or count > (capacity - 8) / 8
                        count > 0 and item_capacity > (capacity - 8 - count * 8) / count
                for row in 0..<count |cursor: mutable i64 = 8, bytes: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> (cursor, bytes, ends, fits):
                    cursor <- |bytes, ends|
                        size: i64 = try length_word(payload, cursor)
                        start: i64 = cursor + 8
                        raise EpisodeError.InvalidObservation if size <= 0 or size > payload.len.i64() - start
                        if fits:
                            bytes.extend(payload[start:start + size])
                            ends.push(bytes.count.i64())
                        start + size
            raise EpisodeError.InvalidObservation if cursor != payload.len.i64()
            Batch{bytes: bytes, ends: ends, affordable: fits}

        def write_word(word: i64, output: mutable view[u8], offset: i64) -> void can[Abort.Panic]:
            requires word >= 0 and offset >= 0 and offset <= output.len.i64() - 8
            for byte in 0..<8 |output|:
                output[offset + byte] <- ((word >> (8 * byte)) & 255).u8()

        # Writes a word whose place the caller has not proved. A word that
        # does not fit is a resource limit and leaves the output unchanged.
        def place_word(word: i64, output: mutable view[u8], offset: i64) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if word < 0
            raise EpisodeError.ResourceLimit if offset < 0 or offset > output.len.i64() - 8
            write_word(word, output, offset)

        def pack(items: view[u8], lengths: view[i64], stride: i64, output: mutable view[u8]) -> i64 error[EpisodeError] can[Abort.Panic]:
            requires stride > 0
            try place_word(lengths.len.i64(), output, 0)
            for row, size in lengths.enumerate() |offset: mutable i64 = 8, output| -> offset:
                try place_word(size, output, offset)
                for index, byte in items[row.i64() * stride:row.i64() * stride + size].enumerate() |output|:
                    output[offset + 8 + index.i64()] <- byte
                offset += 8 + size


module MapWitness:
    private:
        def same(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and (all index in 0..<left.len where left[index] == right[index])

        struct Row:
            start: i64
            inputs: i64
            limit: i64

        def offsets(witness: view[i64], widths: view[i64], limit: i64) -> darray[Row] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            while cursor < witness.len.i64() |cursor: mutable i64 = 0, rows: mutable darray[Row] = []| -> rows:
                cursor <- |rows|
                    raise EpisodeError.ResourceLimit if rows.count.i64() >= limit
                    raise EpisodeError.InvalidContract if witness.len.i64() - cursor < 2
                    next_row: Row =
                        arity: i64 = witness[cursor + 1]
                        raise EpisodeError.InvalidContract if arity < 0
                        inputs: i64 =
                            start: i64 = cursor + 2
                            origin: i64 = witness[cursor]
                            if origin == -1 or origin == -2:
                                try GraphTape::field_end(witness, start)
                            elif widths.len > 0:
                                raise EpisodeError.UnsupportedWitness if origin < 0
                                raise EpisodeError.InvalidContract if origin.usize() >= widths.len
                                for _ in 0..<widths[origin] |position: mutable i64 = start| -> position:
                                    position <- try GraphTape::field_end(witness, position)
                            else:
                                raise EpisodeError.UnsupportedWitness if origin < 0
                                start
                        raise EpisodeError.InvalidContract if arity > witness.len.i64() - inputs
                        Row{start: cursor, inputs: inputs, limit: inputs + arity}
                    rows.push(next_row)
                    next_row.limit

        def dependency_mask(witness: view[i64], rows: view[Row], root: i64, include_maps: bool = false) -> darray[bool] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if root < 0 or root.usize() >= rows.len
            for offset in 0..<(root + 1) |used: mutable darray[bool] = [index == root for index in 0..<rows.len.i64()]| -> used:
                index: i64 = root - offset
                if used[index]:
                    row: Row = rows[index]
                    raise EpisodeError.UnsupportedWitness if witness[row.start] == -2 and not include_maps
                    for child in witness[row.inputs:row.limit] |used|:
                        raise EpisodeError.InvalidContract if child < 0 or child >= index
                        used[child] <- true

        def extract_rows(witness: view[i64], rows: view[Row], used: view[bool]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for index, row in rows.enumerate() |remap: mutable darray[i64] = [-1 for _ in rows], next_index: mutable i64 = 0, words: mutable darray[i64] = []| -> words:
                if used[index]:
                    words.extend(witness[row.start:row.inputs])
                    for child in witness[row.inputs:row.limit] |words|:
                        words.push(remap[child])
                    remap[index] <- next_index
                    next_index += 1

    public:
        struct Branches:
            source: darray[i64]
            body: darray[i64]

        struct NestedBody:
            depth: i64
            witness: darray[i64]

        def map_subtree(witness: view[i64], widths: view[i64], ordinal: i64, limit: i64) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            rows: darray[Row] = try offsets(witness, widths, limit)
            used: darray[bool] = try dependency_mask(witness, rows[0:rows.count], ordinal, true)
            extract_rows(witness, rows[0:rows.count], used[0:used.count])

        # Follow supplied-source maps into their singleton body scopes.
        # The innermost graph is extracted once, independently of nesting depth.
        def nested_body(witness: view[i64], source: view[i64], target: view[i64], widths: view[i64], limit: i64) -> NestedBody error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if source.len < 2 or target.len < 2 or source[0] != target[0]
            rows: darray[Row] = try offsets(witness, widths, limit)
            raise EpisodeError.UnsupportedWitness if rows.count == 0
            depth, leaf, used =
                while witness[rows[root].start] == -2 |depth: mutable i64 = 0, root: mutable i64 = rows.count.i64() - 1, used: mutable darray[bool] = [false for _ in rows]| -> (depth, root, used):
                    raise EpisodeError.InvalidContract if:
                        depth + 1 >= source.len.i64() or depth + 1 >= target.len.i64()
                        source[depth] != source[0] or target[depth] != source[0]
                    root <- |used|
                        first, body =
                            lifted: Row = rows[root]
                            raise EpisodeError.InvalidContract if:
                                lifted.limit - lifted.inputs != 2
                                not same(witness[lifted.start + 3:lifted.inputs], source[depth + 1:source.len])
                            (witness[lifted.inputs + 1], witness[lifted.inputs])
                        raise EpisodeError.InvalidContract if body < 0 or body >= root or first < 0 or first >= root
                        used[first] <-
                            supplied: Row = rows[first]
                            raise EpisodeError.UnsupportedWitness if witness[supplied.start] != -1
                            if supplied.limit == supplied.inputs and same(witness[supplied.start + 3:supplied.inputs], source[depth:source.len]):
                                true
                            else:
                                raise EpisodeError.InvalidContract
                        used[root] <- true
                        body
                    depth += 1
            raise EpisodeError.UnsupportedWitness if depth == 0
            body_mask: darray[bool] = try dependency_mask(witness, rows[0:rows.count], leaf)
            raise EpisodeError.InvalidContract if any index in 0..<rows.count where not used[index] and not body_mask[index]
            NestedBody{depth: depth, witness: extract_rows(witness, rows[0:rows.count], body_mask[0:body_mask.count])}

        # Remap each subtree separately. A node reachable from both sides is
        # copied into both tapes and checked in each side's own type context.
        def split(witness: view[i64], source: view[i64], element: view[i64], widths: view[i64], limit: i64, nested: bool = false) -> Branches error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                source.len == 0 or element.len == 0
                not same(source[1:source.len], element)
            rows: darray[Row] = try offsets(witness, widths, limit)
            raise EpisodeError.UnsupportedWitness if rows.count == 0
            branches: view[Row] = rows[0:rows.count - 1]
            source_node, body_node =
                lifted: Row = rows[rows.count - 1]
                raise EpisodeError.UnsupportedWitness if witness[lifted.start] != -2 or lifted.limit - lifted.inputs != 2
                raise EpisodeError.InvalidContract if not same(witness[lifted.start + 3:lifted.inputs], element)
                (witness[lifted.inputs + 1], witness[lifted.inputs])
            source_mask: darray[bool] = try dependency_mask(witness, branches, source_node)
            body_mask: darray[bool] = try dependency_mask(witness, branches, body_node, nested)
            raise EpisodeError.InvalidContract if any index in 0..<branches.len where not source_mask[index] and not body_mask[index]
            Branches{source: extract_rows(witness, branches, source_mask[0:source_mask.count]), body: extract_rows(witness, branches, body_mask[0:body_mask.count])}

        def body(witness: view[i64], source: view[i64], element: view[i64], widths: view[i64], limit: i64, nested: bool = false) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            branches: Branches = try split(witness, source, element, widths, limit, nested)
            raise EpisodeError.UnsupportedWitness if branches.source.count < 3 or branches.source[0] != -1
            raise EpisodeError.InvalidContract if:
                branches.source[1] != 0 or branches.source[2] != branches.source.count.i64() - 3
                not same(branches.source[3:branches.source.count], source)
            branches.body

struct SequenceOutcome:
    spent: i64
    attempts: i64
    written: i64

extend Native:
    public:
        def prepare_sequence_map(experts: darray[PortExpert], element: PortType, source: view[i64], episode: GraphEpisode, witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            body: darray[i64] = try MapWitness::body(witness, source, element.tokens[0:element.tokens.count], witness[0:0], episode.tape_cells)
            try prepare_graph(experts, [element], episode, body[0:body.count])

        def prepare_typed_sequence_map(contracts: GraphContracts, element: PortType, source: view[i64], episode: GraphEpisode, target: view[i64], witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            body: darray[i64] =
                widths: darray[i64] = try GraphTape::binding_widths(contracts)
                try MapWitness::body(witness, source, element.tokens[0:element.tokens.count], widths[0:widths.count], episode.tape_cells)
            try prepare_typed_graph(contracts, [element], episode, target, body[0:body.count])

        def run_sequence_map(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], scratch: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if:
                program.len < 4 or program[0] != 1 or program[1] < 0 or program[2] <= 0 or program[3] <= 0
                not (confidence >= 0.0 and confidence <= 1.0)
            calls: darray[GraphCall] = try packed_calls(paths, columns)
            cost, applications, ports = try tape_statistics(program[4:program.len], calls[0:calls.count], 1, program[1])
            loaded: mutable darray[BoundStep?] = []
            try apply_sequence(program, calls[0:calls.count], loaded[0:0], program[1], cost, applications, ports, confidence, payload, scratch, output) can Global{Read,Write}

        def prepare_computed_map(experts: darray[PortExpert], givens: darray[PortType], element: PortType, sequence: PortType, source_capacity: i64, episode: GraphEpisode, witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if source_capacity <= 0
            source, body =
                branches: MapWitness::Branches = try MapWitness::split(witness, sequence.tokens[0:sequence.tokens.count], element.tokens[0:element.tokens.count], witness[0:0], episode.tape_cells)
                stage: GraphEpisode = source_episode(episode, sequence.handle, source_capacity)
                (try prepare_graph(experts, givens, stage, branches.source[0:branches.source.count]),
                 try prepare_graph(experts, [element], episode, branches.body[0:branches.body.count]))
            pack_map(source, body)

        def prepare_typed_computed_map(contracts: GraphContracts, givens: darray[PortType], element: PortType, sequence: PortType, source_capacity: i64, episode: GraphEpisode, target: view[i64], witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if source_capacity <= 0
            source, body =
                sequence_tokens: view[i64] = sequence.tokens[0:sequence.tokens.count]
                branches: MapWitness::Branches =
                    widths: darray[i64] = try GraphTape::binding_widths(contracts)
                    try MapWitness::split(witness, sequence_tokens, element.tokens[0:element.tokens.count], widths[0:widths.count], episode.tape_cells)
                stage: GraphEpisode = source_episode(episode, sequence.handle, source_capacity)
                (try prepare_typed_graph(contracts, givens, stage, sequence_tokens, branches.source[0:branches.source.count]),
                 try prepare_typed_graph(contracts, [element], episode, target, branches.body[0:branches.body.count]))
            pack_map(source, body)

        def run_computed_map(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], scratch: mutable view[u8], sequence: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.ResourceLimit if output.len < 8
            calls: darray[GraphCall] = try packed_calls(paths, columns)
            checked: CheckedMap = try check_computed(program, calls[0:calls.count])
            loaded: mutable darray[BoundStep?] = []
            try apply_computed(program, checked, calls[0:calls.count], loaded[0:0], program[2], confidence, payload, ends, scratch, sequence, output) can Global{Read,Write}

    private:
        struct TapePrice:
            cost: i64
            applications: i64
            ports: i64

        struct CheckedMap:
            source_end: i64
            source_price: TapePrice
            body_price: TapePrice

        def check_computed(program: view[i64], calls: view[GraphCall]) -> CheckedMap error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if program.len < 9
            source_end: i64 = program[0]
            raise EpisodeError.InvalidContract if source_end < 4 or source_end > program.len.i64() - 5
            source_price: TapePrice =
                cost, applications, ports =
                    source: view[i64] = program[1:source_end + 1]
                    raise EpisodeError.InvalidContract if source[0] < 0 or source[1] < 0 or source[2] <= 0 or source[3] <= 0
                    try tape_statistics(source[4:source.len], calls, source[0], source[1])
                TapePrice{cost: cost, applications: applications, ports: ports}
            body_price: TapePrice =
                cost, applications, ports =
                    body: view[i64] = program[source_end + 1:program.len]
                    raise EpisodeError.InvalidContract if body[0] <= 0 or body[1] != program[2] or body[2] <= 0 or body[3] <= 0
                    try tape_statistics(body[4:body.len], calls, 1, body[1])
                TapePrice{cost: cost, applications: applications, ports: ports}
            CheckedMap{source_end: source_end, source_price: source_price, body_price: body_price}

        def apply_computed(program: view[i64], checked: CheckedMap, calls: view[GraphCall], loaded: mutable view[BoundStep?], budget: i64, confidence: f64, payload: view[u8], ends: view[i64], scratch: mutable view[u8], sequence: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            source, body =
                source_end: i64 = checked.source_end
                (program[1:source_end + 1], program[source_end + 1:program.len])
            produced, written = |scratch, sequence, loaded|
                lengths: mutable i64[1] = []
                choices: mutable i64[1] = []
                result: Outcome = |scratch, sequence, lengths, choices, loaded|
                    given_count: i64 = source[0]
                    stage: GraphEpisode = GraphEpisode{target: 0, budget: budget, capacity: source[2], intermediate_capacity: source[3], confidence: confidence, tape_cells: 0}
                    try check_observations(stage, given_count, payload, ends, sequence.len, 1, 1)
                    price: TapePrice = checked.source_price
                    try execute_graph_stage(calls, loaded, source[4:source.len], price.cost, price.applications, price.ports, given_count, false, stage, payload, ends, scratch, sequence, lengths[0:1], choices[0:1]) can Global{Read,Write}
                (result, lengths[0])
            if produced.accepted == 0:
                return SequenceOutcome{spent: produced.spent, attempts: produced.attempts, written: 0}
            mapped: SequenceOutcome = |loaded, scratch, output|
                remaining: i64 = budget - produced.spent
                price: TapePrice = checked.body_price
                if body[0] == 1:
                    try apply_sequence(body, calls, loaded, remaining, price.cost, price.applications, price.ports, confidence, sequence[0:written], scratch, output) can Global{Read,Write}
                else:
                    try apply_nested(body[0], body, calls, loaded, remaining, price.cost, price.applications, price.ports, confidence, sequence[0:written], scratch, output) can Global{Read,Write}
            SequenceOutcome{spent: produced.spent + mapped.spent, attempts: produced.attempts + mapped.attempts, written: mapped.written}

        struct MappedLeaves:
            outcome: Outcome
            bytes: darray[u8]
            lengths: darray[i64]

        def map_leaves(codes: view[i64], calls: view[GraphCall], loaded: mutable view[BoundStep?], cost: i64, applications: i64, ports: i64, episode: GraphEpisode, payload: view[u8], ends: view[i64], scratch: mutable view[u8]) -> MappedLeaves error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires episode.capacity > 0 and ends.len.i64() <= 9223372036854775807 / episode.capacity
            elements: mutable darray[u8] = [0 for _ in 0..<(ends.len.i64() * episode.capacity)]
            lengths: mutable darray[i64] = [0 for _ in ends]
            outcome: Outcome = |elements, lengths, scratch, loaded|
                choices: mutable darray[i64] = [0 for _ in ends]
                try execute_graph_stage(calls, loaded, codes, cost, applications, ports, 1, false, episode, payload, ends, scratch, elements[0:elements.count], lengths[0:lengths.count], choices[0:choices.count]) can Global{Read,Write}
            MappedLeaves{outcome: outcome, bytes: elements, lengths: lengths}

        def source_episode(episode: GraphEpisode, target: i64, capacity: i64) -> GraphEpisode:
            GraphEpisode{target: target, budget: episode.budget, capacity: capacity, intermediate_capacity: episode.intermediate_capacity, confidence: episode.confidence, tape_cells: episode.tape_cells}

        def pack_map(source: darray[i64], body: darray[i64], depth: i64 = 1) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            prepared: mutable darray[i64] =
                for word in source |image: mutable darray[i64] = [source.count.i64()]| -> image:
                    image.push(word)
            for index, word in body.enumerate() |prepared| -> prepared:
                prepared.push(depth if index == 0 else word)

        def apply_sequence(program: view[i64], calls: view[GraphCall], loaded: mutable view[BoundStep?], budget: i64, cost: i64, applications: i64, ports: i64, confidence: f64, payload: view[u8], scratch: mutable view[u8], output: mutable view[u8]) -> SequenceOutcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if program.len < 4 or budget < 0
            capacity: i64 = program[2]
            raise EpisodeError.InvalidContract if capacity <= 0
            outcome, written = |scratch, output, loaded|
                episode: GraphEpisode = GraphEpisode{target: 0, budget: budget, capacity: capacity, intermediate_capacity: program[3], confidence: confidence, tape_cells: 0}
                codes: view[i64] = program[4:program.len]
                batch: PackedSequence::Batch =
                    affordable: i64 = 0 if cost < 0 else episode.budget / cost if cost > 0 else payload.len.i64()
                    try PackedSequence::unpack(payload, output.len.i64(), capacity, affordable)
                if not batch.affordable:
                    return SequenceOutcome{spent: 0, attempts: 0, written: 0}
                if batch.ends.count == 0:
                    try emit_empty_sequence(output)
                    return SequenceOutcome{spent: 0, attempts: 0, written: 8}
                ends: view[i64] = batch.ends[0:batch.ends.count]
                raise EpisodeError.ResourceLimit if ends.len.i64() > 9223372036854775807 / capacity
                mapped: MappedLeaves = try map_leaves(codes, calls, loaded, cost, applications, ports, episode, batch.bytes[0:batch.bytes.count], ends, scratch) can Global{Read,Write}
                if mapped.outcome.accepted == batch.ends.count.i64():
                    (mapped.outcome, try PackedSequence::pack(mapped.bytes[0:mapped.bytes.count], mapped.lengths[0:mapped.lengths.count], capacity, output))
                else:
                    (mapped.outcome, 0)
            SequenceOutcome{spent: outcome.spent, attempts: outcome.attempts, written: written}

        def emit_empty_sequence(output: mutable view[u8]) -> void error[EpisodeError] can[Abort.Panic]:
            try PackedSequence::place_word(0, output, 0)

include "./nested_sequence.elisa.inc"
include "./graph_map_execution.elisa.inc"
