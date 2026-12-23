# Handles are local to one planner catalog. ABI 2 receives ordered spans.
struct PortExpert:
    library: cstr
    inputs: darray[i64]
    output: i64
    cost: i64
    abi: i32

struct PortType:
    handle: i64
    tokens: darray[i64]

struct GraphEpisode:
    target: i64
    budget: i64
    confidence: f64
    capacity: i64
    intermediate_capacity: i64
    tape_cells: i64

struct GraphContracts:
    # One output followed by the ordered inputs for each contract.
    # Negative tokens denote variables in order of first occurrence.
    arities: darray[i64]
    patterns: darray[i64]
    ends: darray[i64]
    costs: darray[i64]

module GraphTape:
    private:
        struct Node:
            type_handle: i64
            opcode: i64
            first: i64
            limit: i64
            price: i64
            tokens: darray[i64] = []

        struct TermSpan:
            first: i64
            limit: i64

        struct ExpandedSize:
            calls: i64
            words: i64

        def tokens_match(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and (all p in 0..<left.len where left[p] == right[p])

        def given_index(term: view[i64], givens: darray[PortType]&) -> i64 error[EpisodeError] can[Abort.Panic]:
            for index, value in givens.enumerate():
                return index if tokens_match(term, value.tokens[0:value.tokens.count])
            raise EpisodeError.InvalidContract

        def term_end(tokens: view[i64], arities: view[i64], first: i64, limit: i64, variables: bool) -> i64 error[EpisodeError] can[Abort.Panic]:
            while pending > 0 |cursor: mutable i64 = first, pending: mutable i64 = 1| -> cursor:
                raise EpisodeError.InvalidContract if cursor >= limit
                token: i64 = tokens[cursor]
                cursor += 1
                pending -= 1
                if token < 0:
                    raise EpisodeError.InvalidContract if not variables
                else:
                    raise EpisodeError.InvalidContract if token.usize() >= arities.len
                    arity: i64 = arities[token]
                    raise EpisodeError.InvalidContract if arity < 0 or arity > limit - cursor - pending
                    pending += arity

        def bindings_of(witness: view[i64], arities: view[i64], start: i64, count: i64) -> (bindings: darray[TermSpan], cursor: i64) error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            # Each binding precedes the child ordinals and is length-prefixed.
            for _ in 0..<count |bindings: mutable darray[TermSpan] = [], cursor: mutable i64 = start| -> (bindings, cursor):
                limit: i64 = try field_end(witness, cursor)
                raise EpisodeError.InvalidContract if (try term_end(witness, arities, cursor + 1, limit, false)) != limit
                bindings.push(TermSpan{first: cursor + 1, limit: limit})
                cursor <- limit

        def instance(pattern: view[i64], witness: view[i64], bindings: view[TermSpan], limit: i64) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            for token in pattern |result: mutable darray[i64] = []| -> result:
                if token >= 0:
                    raise EpisodeError.ResourceLimit if result.count.i64() >= limit
                    result.push(token)
                else:
                    term: TermSpan = bindings[-1 - token]
                    raise EpisodeError.ResourceLimit if term.limit - term.first > limit - result.count.i64()
                    result.extend(witness[term.first:term.limit])

        def price_with_child(price: i64, child: i64, budget: i64) -> i64:
            if price < 0 or child < 0 or child > budget - price:
                -1
            else:
                price + child

        def matches_instance(pattern: view[i64], witness: view[i64], bindings: view[TermSpan], actual: view[i64]) -> bool can[Abort.Panic]:
            # Compare complete substituted blocks without allocating port types.
            for token in pattern |cursor: mutable i64 = 0| -> cursor == actual.len.i64():
                cursor <-
                    if token >= 0:
                        return false if cursor.usize() >= actual.len or actual[cursor] != token
                        cursor + 1
                    else:
                        size: i64 =
                            term: TermSpan = bindings[-1 - token]
                            size: i64 = term.limit - term.first
                            return false if size > actual.len.i64() - cursor
                            if tokens_match(witness[term.first:term.limit], actual[cursor:cursor + size]):
                                size
                            else:
                                return false
                        cursor + size

        def typed_application(witness: view[i64], nodes: darray[Node]&, contracts: GraphContracts&, origin: i64, arity: i64, start: i64, budget: i64, type_cells: i64) -> Node error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.UnsupportedWitness if origin < 0
            raise EpisodeError.InvalidContract if origin.usize() >= contracts.ends.count or arity < 0
            first, price, tokens =
                arities: view[i64] = contracts.arities[0:contracts.arities.count]
                pattern: view[i64] = try rule_pattern(contracts, origin)
                bindings, first = try bindings_of(witness, arities, start, try binding_width(pattern))
                raise EpisodeError.InvalidContract if arity > witness.len.i64() - first
                finish_output: i64 = try term_end(pattern, arities, 0, pattern.len.i64(), true)
                price: i64 =
                    finish, price =
                        cost: i64 = contracts.costs[origin]
                        for child in witness[first:first + arity] |cursor: mutable i64 = finish_output, price: mutable i64 = cost if cost <= budget else -1| -> (cursor, price):
                            raise EpisodeError.InvalidContract if child < 0 or child.usize() >= nodes.count
                            cursor <-
                                finish: i64 = try term_end(pattern, arities, cursor, pattern.len.i64(), true)
                                matches: bool =
                                    actual: darray[i64]& = &nodes[child].tokens
                                    matches_instance(pattern[cursor:finish], witness, bindings[0:bindings.count], actual[0:actual.count])
                                if matches:
                                    finish
                                else:
                                    raise EpisodeError.InvalidContract
                            price <- price_with_child(price, nodes[child].price, budget)
                    raise EpisodeError.InvalidContract if finish != pattern.len.i64()
                    price
                (first, price, try instance(pattern[0:finish_output], witness, bindings[0:bindings.count], type_cells))
            Node{type_handle: -1, opcode: origin, first: first, limit: first + arity, price: price, tokens: tokens}

        def nodes_of(witness: view[i64], givens: darray[PortType]&, experts: darray[PortExpert]&, contracts: GraphContracts&, typed: bool, episode: GraphEpisode, sequence: i64 = -1) -> darray[Node] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            while cursor.usize() < witness.len |cursor: mutable i64 = 0, nodes: mutable darray[Node] = [], type_cells: mutable i64 = episode.tape_cells| -> nodes:
                cursor <- |nodes, type_cells|
                    raise EpisodeError.ResourceLimit if nodes.count.i64() >= episode.tape_cells
                    raise EpisodeError.InvalidContract if witness.len.i64() - cursor < 2
                    node: Node =
                        origin: i64 = witness[cursor]
                        arity: i64 = witness[cursor + 1]
                        first: i64 = cursor + 2
                        if origin == -1:
                            raise EpisodeError.InvalidContract if arity != 0
                            limit: i64 = try field_end(witness, first)
                            index: i64 = -1 if sequence >= 0 else try given_index(witness[first + 1:limit], givens)
                            tokens: darray[i64] =
                                raise EpisodeError.ResourceLimit if typed and limit - first - 1 > type_cells
                                witness[first + 1:limit].clone() if typed else []
                            Node{type_handle: givens[index].handle if index >= 0 else -1, opcode: -1 - index if index >= 0 else -1, first: limit, limit: limit, price: 0, tokens: tokens}
                        elif origin == -2 and sequence >= 0:
                            raise EpisodeError.InvalidContract if arity != 2
                            inputs: i64 = try field_end(witness, first)
                            raise EpisodeError.InvalidContract if witness.len.i64() - inputs < 2
                            tokens: darray[i64] =
                                body, source =
                                    body: i64 = witness[inputs]
                                    source: i64 = witness[inputs + 1]
                                    raise EpisodeError.InvalidContract if body < 0 or body.usize() >= nodes.count or source < 0 or source.usize() >= nodes.count
                                    (body, source)
                                valid: bool =
                                    supplied: darray[i64]& = &nodes[source].tokens
                                    supplied.count >= 2 and supplied[0] == sequence and tokens_match(supplied[1:supplied.count], witness[first + 1:inputs])
                                if valid:
                                    value: darray[i64]& = &nodes[body].tokens
                                    raise EpisodeError.ResourceLimit if value.count.i64() >= type_cells
                                    for token in value |result: mutable darray[i64] = [sequence]| -> result:
                                        result.push(token)
                                else:
                                    raise EpisodeError.InvalidContract
                            Node{type_handle: -1, opcode: -2, first: inputs, limit: inputs + 2, price: 0, tokens: tokens}
                        elif typed:
                            try typed_application(witness, nodes, contracts, origin, arity, first, episode.budget, type_cells)
                        else:
                            raise EpisodeError.UnsupportedWitness if origin < 0
                            raise EpisodeError.InvalidContract if origin.usize() >= experts.count
                            expert: PortExpert& = &experts[origin]
                            raise EpisodeError.InvalidContract if arity != expert.inputs.count.i64() or arity > witness.len.i64() - first
                            limit: i64 = first + arity
                            price: i64 =
                                for port, child in witness[first:limit].enumerate() |price: mutable i64 = expert.cost if expert.cost <= episode.budget else -1| -> price:
                                    raise EpisodeError.InvalidContract if:
                                        child < 0 or child.usize() >= nodes.count
                                        nodes[child].type_handle != expert.inputs[port]
                                    price <- price_with_child(price, nodes[child].price, episode.budget)
                            Node{type_handle: expert.output, opcode: origin, first: first, limit: limit, price: price}
                    type_cells -= node.tokens.count.i64()
                    nodes.push(node)
                    node.limit

        def reachable(witness: view[i64], nodes: view[Node]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            for offset in 0..<nodes.len |used: mutable darray[bool] = [false for _ in nodes]|:
                index: i64 = nodes.len.i64() - 1 - offset.i64()
                raise EpisodeError.InvalidContract if index + 1 < nodes.len.i64() and not used[index]
                for child in witness[nodes[index].first:nodes[index].limit] |used|:
                    used[child] <- true

    public:
        struct Tape:
            codes: darray[i64]
            cost: i64
            applications: i64
            ports: i64

        struct MapPort:
            ordinal: i64
            source: darray[i64]
            target: darray[i64]
            nested: bool

        struct Composition:
            codes: darray[i64]
            maps: darray[MapPort]

    private:
        def check_givens(givens: darray[PortType]&, episode: GraphEpisode) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if episode.target < 0 or episode.budget < 0 or episode.tape_cells < 0
            for index, given in givens.enumerate():
                raise EpisodeError.InvalidContract if given.handle < 0 or given.tokens.count == 0 or (any token in given.tokens where token < 0)
                for predecessor in 0..<index:
                    other: PortType& = &givens[predecessor]
                    raise EpisodeError.InvalidContract if other.handle == given.handle or tokens_match(other.tokens[0:other.tokens.count], given.tokens[0:given.tokens.count])
        # Count each child occurrence without expanding a shared subtree.
        def check_expanded_shape(witness: view[i64], nodes: view[Node], invocations: i64, cells: i64) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            for node in nodes |counts: mutable darray[ExpandedSize] = []|:
                size: ExpandedSize =
                    own: i64 = 1 if node.opcode >= 0 else 0
                    raise EpisodeError.InvocationLimit if own > invocations
                    raise EpisodeError.ResourceLimit if cells == 0
                    for child in witness[node.first:node.limit] |calls: mutable i64 = own, words: mutable i64 = 1| -> ExpandedSize{calls: calls, words: words}:
                        shared: ExpandedSize = counts[child]
                        raise EpisodeError.InvocationLimit if shared.calls > invocations - calls
                        raise EpisodeError.ResourceLimit if shared.words > cells - words
                        calls += shared.calls
                        words += shared.words
                counts <- counts.push(size)

        def emit(witness: view[i64], nodes: darray[Node]&, episode: GraphEpisode, invocations: i64 = -1) -> Tape error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            last: i64 = nodes.count.i64() - 1
            try reachable(witness, nodes[0:nodes.count])
            if invocations >= 0:
                try check_expanded_shape(witness, nodes[0:nodes.count], invocations, episode.tape_cells)
            cost: i64 = nodes[last].price
            if cost < 0:
                return Tape{codes: [], cost: -1, applications: 0, ports: 0}
            while pending.count > 0 |pending: mutable darray[i64] = [last], codes: mutable darray[i64] = [], applications: mutable i64 = 0, ports: mutable i64 = 0| -> Tape{codes: codes, cost: cost, applications: applications, ports: ports}:
                item: i64 = pending.pop()
                node: Node = nodes[item if item >= 0 else -1 - item]
                if item >= 0 and node.first < node.limit:
                    raise EpisodeError.ResourceLimit if node.limit - node.first + 1 > episode.tape_cells - pending.count.i64() - codes.count.i64()
                    pending.push(-1 - item)
                    for offset in 0..<(node.limit - node.first) |pending|:
                        pending.push(witness[node.limit - 1 - offset])
                else:
                    raise EpisodeError.ResourceLimit if codes.count.i64() == episode.tape_cells
                    codes.push(node.opcode)
                    applications += 1 if node.opcode >= 0
                    ports <- node.limit - node.first if node.limit - node.first > ports

    public:
        def field_end(witness: view[i64], start: i64) -> i64 error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if start < 0 or start.usize() >= witness.len
            size: i64 = witness[start]
            raise EpisodeError.InvalidContract if size <= 0 or size > witness.len.i64() - start - 1
            start + 1 + size

        def rule_pattern[@catalog](contracts: GraphContracts& @catalog, index: i64) -> view[i64] @catalog error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if index < 0 or index.usize() >= contracts.ends.count
            first: i64 = contracts.ends[index - 1] if index > 0 else 0
            limit: i64 = contracts.ends[index]
            raise EpisodeError.InvalidContract if first < 0 or limit <= first or limit.usize() > contracts.patterns.count
            contracts.patterns[first:limit]

        def binding_width(pattern: view[i64]) -> i64 error[EpisodeError] can[Abort.Panic]:
            for token in pattern |count: mutable i64 = 0| -> count:
                if token < 0:
                    index: i64 = -1 - token
                    raise EpisodeError.InvalidContract if index > count
                    count += 1 if index == count

        def binding_widths(contracts: GraphContracts&) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            for index, _ in contracts.ends.enumerate() |widths: mutable darray[i64] = []| -> widths:
                widths.push(try binding_width(try rule_pattern(contracts, index.i64())))

        def compile(witness: view[i64], givens: darray[PortType]&, experts: darray[PortExpert]&, episode: GraphEpisode, invocations: i64 = -1) -> Tape error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try check_givens(givens, episode)
            for expert in experts:
                raise EpisodeError.InvalidContract if:
                    expert.output < 0 or expert.cost <= 0 or (any handle in expert.inputs where handle < 0)
                    expert.abi != 2 and (expert.abi != 1 or expert.inputs.count != 1)
            return Tape{codes: [], cost: -1, applications: 0, ports: 0} if witness.len == 0
            nodes: darray[Node] =
                contracts: GraphContracts = GraphContracts{arities: [], patterns: [], ends: [], costs: []}
                try nodes_of(witness, givens, experts, contracts, false, episode)
            raise EpisodeError.InvalidContract if nodes[nodes.count - 1].type_handle != episode.target
            try emit(witness, nodes, episode, invocations)

    private:
        def infer_typed(witness: view[i64], givens: darray[PortType]&, contracts: GraphContracts&, target: view[i64], episode: GraphEpisode, sequence: i64) -> darray[Node] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try check_givens(givens, episode)
            raise EpisodeError.InvalidContract if contracts.ends.count != contracts.costs.count
            for index, stop in contracts.ends.enumerate() |first: mutable i64 = 0|:
                raise EpisodeError.InvalidContract if stop <= first or stop.usize() > contracts.patterns.count or contracts.costs[index] <= 0
                first <- stop
            raise EpisodeError.InvalidContract if (contracts.ends[contracts.ends.count - 1] if contracts.ends.count > 0 else 0) != contracts.patterns.count.i64()
            arities: view[i64] = contracts.arities[0:contracts.arities.count]
            raise EpisodeError.InvalidContract if (try term_end(target, arities, 0, target.len.i64(), false)) != target.len.i64()
            for given in givens:
                raise EpisodeError.InvalidContract if (try term_end(given.tokens[0:given.tokens.count], arities, 0, given.tokens.count.i64(), false)) != given.tokens.count.i64()
            return [] if witness.len == 0
            nodes: darray[Node] =
                experts: darray[PortExpert] = []
                try nodes_of(witness, givens, experts, contracts, true, episode, sequence)
            matches: bool =
                actual: darray[i64]& = &nodes[nodes.count - 1].tokens
                tokens_match(actual[0:actual.count], target)
            if matches:
                nodes
            else:
                raise EpisodeError.InvalidContract

    public:
        def compile_typed(witness: view[i64], givens: darray[PortType]&, contracts: GraphContracts&, target: view[i64], episode: GraphEpisode, invocations: i64 = -1) -> Tape error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            nodes: darray[Node] = try infer_typed(witness, givens, contracts, target, episode, -1)
            return Tape{codes: [], cost: -1, applications: 0, ports: 0} if nodes.count == 0
            try emit(witness, nodes, episode, invocations)

        def compose(witness: view[i64], givens: darray[PortType]&, contracts: GraphContracts&, target: view[i64], episode: GraphEpisode, sequence: i64) -> Composition error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if sequence < 0 or sequence.usize() >= contracts.arities.count or contracts.arities[sequence] != 1
            nodes: darray[Node] = try infer_typed(witness, givens, contracts, target, episode, sequence)
            raise EpisodeError.UnsupportedWitness if nodes.count == 0 or nodes[nodes.count - 1].opcode < 0
            try reachable(witness, nodes[0:nodes.count])
            while pending.count > 0 |pending: mutable darray[i64] = [nodes.count.i64() - 1], codes: mutable darray[i64] = [], maps: mutable darray[MapPort] = [], slots: mutable darray[i64] = [-1 for _ in nodes]| -> Composition{codes: codes, maps: maps}:
                raise EpisodeError.ResourceLimit if codes.count.i64() >= episode.tape_cells
                item: i64 = pending.pop()
                index: i64 = item if item >= 0 else -1 - item
                node: Node& = &nodes[index]
                if node.opcode == -2:
                    if slots[index] < 0:
                        slots[index] <- maps.count.i64()
                        maps.push(MapPort{ordinal: index, source: nodes[witness[node.first + 1]].tokens, target: node.tokens, nested: nodes[witness[node.first]].opcode == -2})
                    codes.push(-1 - givens.count.i64() - slots[index])
                elif node.opcode == -1:
                    given: i64 = try given_index(node.tokens[0:node.tokens.count], givens)
                    codes.push(-1 - given)
                elif item >= 0 and node.first < node.limit:
                    raise EpisodeError.ResourceLimit if node.limit - node.first + 1 > episode.tape_cells - pending.count.i64() - codes.count.i64()
                    pending.push(-1 - item)
                    for offset in 0..<(node.limit - node.first) |pending|:
                        pending.push(witness[node.limit - 1 - offset])
                else:
                    codes.push(node.opcode)
