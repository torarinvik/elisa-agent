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

module GraphTape:
    private:
        struct Node:
            type_handle: i64
            opcode: i64
            first: i64
            limit: i64
            price: i64

        def tokens_match(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and (all p in 0..<left.len where left[p] == right[p])

        def given_index(term: view[i64], givens: darray[PortType]&) -> i64 error[EpisodeError] can[Abort.Panic]:
            for index, value in givens.enumerate():
                return index if tokens_match(term, value.tokens[0:value.tokens.count])
            raise EpisodeError.InvalidContract

        def nodes_of(witness: view[i64], givens: darray[PortType]&, experts: darray[PortExpert]&, episode: GraphEpisode) -> darray[Node] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            while cursor.usize() < witness.len |cursor: mutable i64 = 0, nodes: mutable darray[Node] = []| -> nodes:
                cursor <- |nodes|
                    raise EpisodeError.ResourceLimit if nodes.count.i64() >= episode.tape_cells
                    raise EpisodeError.InvalidContract if witness.len.i64() - cursor < 2
                    node: Node =
                        origin: i64 = witness[cursor]
                        arity: i64 = witness[cursor + 1]
                        first: i64 = cursor + 2
                        if origin == -1:
                            raise EpisodeError.InvalidContract if arity != 0 or first.usize() >= witness.len
                            limit: i64 =
                                length: i64 = witness[first]
                                raise EpisodeError.InvalidContract if length < 1 or length > witness.len.i64() - first - 1
                                first + 1 + length
                            index: i64 = try given_index(witness[first + 1:limit], givens)
                            Node{type_handle: givens[index].handle, opcode: -1 - index, first: limit, limit: limit, price: 0}
                        else:
                            raise EpisodeError.UnsupportedWitness if origin < 0
                            raise EpisodeError.InvalidContract if origin.usize() >= experts.count
                            expert: PortExpert& = &experts[origin]
                            raise EpisodeError.InvalidContract if arity != expert.inputs.count.i64() or arity > witness.len.i64() - first
                            limit: i64 = first + arity
                            price: i64 =
                                for port, child in witness[first:limit].enumerate() |price: mutable i64 = expert.cost if expert.cost <= episode.budget else -1| -> price:
                                    raise EpisodeError.InvalidContract if child < 0 or child.usize() >= nodes.count
                                    raise EpisodeError.InvalidContract if nodes[child].type_handle != expert.inputs[port]
                                    price <-
                                        if price < 0 or nodes[child].price < 0 or nodes[child].price > episode.budget - price:
                                            -1
                                        else:
                                            price + nodes[child].price
                            Node{type_handle: expert.output, opcode: origin, first: first, limit: limit, price: price}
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

        def compile(witness: view[i64], givens: darray[PortType]&, experts: darray[PortExpert]&, episode: GraphEpisode) -> Tape error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if episode.target < 0 or episode.budget < 0 or episode.tape_cells < 0
            for expert in experts:
                raise EpisodeError.InvalidContract if expert.output < 0 or expert.cost <= 0 or (any handle in expert.inputs where handle < 0)
                raise EpisodeError.InvalidContract if expert.abi != 2 and (expert.abi != 1 or expert.inputs.count != 1)
            for index, given in givens.enumerate():
                raise EpisodeError.InvalidContract if given.handle < 0 or given.tokens.count == 0 or (any token in given.tokens where token < 0)
                for predecessor in 0..<index:
                    other: PortType& = &givens[predecessor]
                    raise EpisodeError.InvalidContract if other.handle == given.handle or tokens_match(other.tokens[0:other.tokens.count], given.tokens[0:given.tokens.count])
            if witness.len == 0:
                return Tape{codes: [], cost: -1, applications: 0, ports: 0}
            nodes: darray[Node] = try nodes_of(witness, givens, experts, episode)
            last: i64 = nodes.count.i64() - 1
            raise EpisodeError.InvalidContract if nodes[last].type_handle != episode.target
            try reachable(witness, nodes[0:nodes.count])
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
