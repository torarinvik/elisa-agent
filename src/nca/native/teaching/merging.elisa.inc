"""
The machine left by merging the states of the histories shown (THEORY §52.3).

The histories form a tree: a node for each, with an edge for each observation that followed it, in the order in which
they were met. Histories are taken shortest first, and each joins the earliest state whose evidence never contradicts
its own on anything seen, or becomes a state. Merging works on a copy of the tree.
"""
include "./evidence.elisa.inc"

# The edges in the order they were added. Edge e reads observation `symbols[e]` and leads to `nodes[e]`; `before[e]` and
# `after[e]` are the edges next to it that leave the same node, or -1.
struct HistoryEdges:
    symbols: mutable darray[i64]
    nodes: mutable darray[i64]
    before: mutable darray[i64]
    after: mutable darray[i64]
    # The edge of a node for an observation, or -1 where it was taken away again.
    places: mutable NumberMap

# The tree of the histories shown. Node 0 is the empty one.
struct HistoryTree:
    # Each node's row of evidence, its first and its last edge, or -1.
    known: mutable darray[i64]
    first: mutable darray[i64]
    last: mutable darray[i64]
    edges: mutable HistoryEdges
    evidence: mutable NumberRows

# A machine over numbered observations. State 0 is the first and `answers[s]` is the choice of state s. `moves` has three
# numbers for each move: the state it leaves, the observation read and the state it leads to.
struct TaughtMachine:
    moves: mutable darray[i64]
    places: mutable NumberMap
    answers: mutable darray[i64]

module HistoryTrees:
    public:
        # Observations are numbered from 0 to less than this.
        const Symbols: i64 = 2147483648

        def key(node: i64, symbol: i64) -> i64:
            requires node >= 0 and symbol >= 0
            node * Symbols + symbol

        def empty() -> HistoryTree can[Memory.Allocate]:
            HistoryTree{known: [-1], first: [-1], last: [-1], edges: HistoryEdges{symbols: [], nodes: [], before: [], after: [], places: NumberMaps::empty()}, evidence: Rows::empty()}

        # The edge of a node for an observation, or -1.
        def edge(tree: HistoryTree&, node: i64, symbol: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&tree.edges.places, key(node, symbol), -1)

        def attach(tree: mutable HistoryTree&, node: i64, symbol: i64, target: i64) -> void can[Memory.Allocate, Abort.Panic]:
            added: i64 = tree.edges.symbols.count.i64()
            tree.edges.symbols.push(symbol)
            tree.edges.nodes.push(target)
            tree.edges.before.push(tree.last[node])
            tree.edges.after.push(-1)
            if tree.last[node] >= 0:
                tree.edges.after[tree.last[node]] <- added
            else:
                tree.first[node] <- added
            tree.last[node] <- added
            NumberMaps::put(&tree.edges.places, key(node, symbol), added)

        # Takes the last edge that was added away from its node.
        def detach(tree: mutable HistoryTree&, node: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires tree.last[node] == tree.edges.symbols.count.i64() - 1
            gone: i64 = tree.last[node]
            NumberMaps::put(&tree.edges.places, key(node, tree.edges.symbols[gone]), -1)
            tree.last[node] <- tree.edges.before[gone]
            if tree.last[node] >= 0:
                tree.edges.after[tree.last[node]] <- -1
            else:
                tree.first[node] <- -1
            tree.edges.symbols.resize(gone.usize())
            tree.edges.nodes.resize(gone.usize())
            tree.edges.before.resize(gone.usize())
            tree.edges.after.resize(gone.usize())

        # The node after an observation at a node, a new one where it was never met.
        def follow(tree: mutable HistoryTree&, node: i64, symbol: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ =
                known: i64 = edge(tree, node, symbol)
                return tree.edges.nodes[known] if known >= 0
            fresh: i64 = tree.known.count.i64()
            tree.known.push(-1)
            tree.first.push(-1)
            tree.last.push(-1)
            attach(tree, node, symbol, fresh)
            fresh

        # Adds what a row of evidence tells to what is known at a node.
        def learn(tree: mutable HistoryTree&, node: i64, told: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            Rows::add(&tree.evidence, told)
            tree.known[node] <- |tree|
                both: i64 =
                    row: i64 = tree.evidence.ends.count.i64() - 1
                    Evidence::join(&tree.evidence, tree.known[node], row) if tree.known[node] >= 0 else row
                both if both >= 0 else Evidence::add_conflict(&tree.evidence)

module Machines:
    public:
        # The machine of one state that knows no answer.
        def unlabelled() -> TaughtMachine can[Memory.Allocate]:
            TaughtMachine{moves: [], places: NumberMaps::empty(), answers: [0]}

        def cleared(machine: mutable TaughtMachine&) -> void can[Abort.Panic, Memory.Allocate]:
            machine.moves.resize(0)
            machine.answers.resize(0)
            NumberMaps::clear(&machine.places)

        def add_move(machine: mutable TaughtMachine&, state: i64, symbol: i64, target: i64) -> void can[Memory.Allocate, Abort.Panic]:
            machine.moves.extend([state, symbol, target])
            NumberMaps::put(&machine.places, HistoryTrees::key(state, symbol), target)

        # The machine of these moves, three numbers each, and these answers.
        def made_of(moves: view[i64], answers: view[i64]) -> TaughtMachine can[Memory.Allocate, Abort.Panic]:
            for place in 0..<moves.len / 3 |machine: TaughtMachine = TaughtMachine{moves: [], places: NumberMaps::empty(), answers: answers.clone()}| -> machine:
                add_move(&machine, moves[3 * place], moves[3 * place + 1], moves[3 * place + 2])

        # Puts a machine in the place of another.
        def replace(machine: mutable TaughtMachine&, made: FinishedMachine&) -> void can[Memory.Allocate, Abort.Panic]:
            cleared(machine)
            machine.answers.extend(made.answers[:])
            for number in 0..<made.moves.count / 3 |machine|:
                add_move(machine, made.moves[3 * number], made.moves[3 * number + 1], made.moves[3 * number + 2])

        def finished(machine: TaughtMachine&) -> FinishedMachine can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            FinishedMachine{memory: move memory, moves: machine.moves.clone(), answers: machine.answers.clone()}

        # The state after an observation in a state, or -1.
        def moved(machine: TaughtMachine&, state: i64, symbol: i64) -> i64 can[Abort.Panic]:
            NumberMaps::found(&machine.places, HistoryTrees::key(state, symbol), -1) if state >= 0 else -1

# A machine as it is given to a caller, who keeps it.
struct FinishedMachine:
    memory: owned region
    moves: darray[i64] @memory
    answers: darray[i64] @memory

struct Merging:
    tree: mutable HistoryTree
    # Each node's place among all by length and then by when they were met, and the node at each place.
    order: darray[i64]
    nodes: darray[i64]
    # The nodes that are states, and the state that each node is or -1.
    states: mutable darray[i64]
    state_of: mutable darray[i64]
    # The places of the nodes that states lead to and that are not states, a heap with the least first, and the edge to the
    # node at each place.
    waiting: mutable darray[i64]
    edge_to: mutable darray[i64]
    # What a fold changed, three numbers each: a node, an edge added there or -1, and else what was known there before.
    undo: mutable darray[i64]
    # Folds under way, two numbers each: the node kept, and the next edge of the node merged into it.
    folding: mutable darray[i64]

module Merges:
    private:
        # The nodes in the order of their length and of when they were met.
        def by_length(tree: HistoryTree&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<tree.known.count |nodes: darray[i64] = [0]| -> nodes:
                edge: i64 = tree.first[nodes[place]]
                while at >= 0 |nodes, at: i64 = edge|:
                    nodes.push(tree.edges.nodes[at])
                    at <- tree.edges.after[at]

        def merging_of(tree: HistoryTree&) -> Merging can[Memory.Allocate, Abort.Panic]:
            nodes: darray[i64] = by_length(tree)
            order: darray[i64] =
                for place, node in nodes.enumerate() |order: darray[i64] = [0 for _ in nodes]| -> order:
                    order[node] <- place.i64()
            Merging{tree: tree.clone(), order: order, nodes: nodes, states: [], state_of: [-1 for _ in nodes], waiting: [], edge_to: [-1 for _ in nodes], undo: [], folding: []}

        def wait(merging: mutable Merging&, edge: i64) -> void can[Memory.Allocate, Abort.Panic]:
            place: i64 = merging.order[merging.tree.edges.nodes[edge]]
            merging.edge_to[place] <- edge
            merging.waiting.push(place)
            while at > 0 and merging.waiting[(at - 1) / 2] > place |merging, at: usize = merging.waiting.count - 1|:
                above: usize = (at - 1) / 2
                merging.waiting[at] <- merging.waiting[above]
                merging.waiting[above] <- place
                at <- above

        # Takes the least place off the heap.
        def next_waiting(merging: mutable Merging&) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires merging.waiting.count > 0
            least: i64 = merging.waiting[0]
            _ = |merging|
                left: usize = merging.waiting.count - 1
                moved: i64 = merging.waiting[left]
                merging.waiting[0] <- moved
                merging.waiting.resize(left)
                while 2 * at + 1 < left |merging, at: usize = 0|:
                    child: usize = 2 * at + 2 if 2 * at + 2 < left and merging.waiting[2 * at + 2] < merging.waiting[2 * at + 1] else 2 * at + 1
                    break if merging.waiting[child] >= moved
                    merging.waiting[at] <- merging.waiting[child]
                    merging.waiting[child] <- moved
                    at <- child
            least

        def add_state(merging: mutable Merging&, node: i64) -> void can[Memory.Allocate, Abort.Panic]:
            merging.state_of[node] <- merging.states.count.i64()
            merging.states.push(node)
            while at >= 0 |merging, at: i64 = merging.tree.first[node]|:
                wait(merging, at)
                at <- merging.tree.edges.after[at]

        # Joins what is known at a node to what is known at the one it is merged into, whose edges are next. False where
        # the two cannot be of one state.
        def meet(merging: mutable Merging&, kept: i64, merged: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            mine, theirs = (merging.tree.known[kept], merging.tree.known[merged])
            if theirs >= 0:
                both: i64 = Evidence::join(&merging.tree.evidence, mine, theirs) if mine >= 0 else theirs
                return false if both < 0 or Evidence::conflicting(&merging.tree.evidence, both)
                merging.undo.extend([kept, -1, mine])
                merging.tree.known[kept] <- both
            merging.folding.extend([kept, merging.tree.first[merged]])
            true

        # Merges a node and all after it into another, depth first. False where something contradicts, with the changes so
        # far noted.
        def fold(merging: mutable Merging&, kept: i64, merged: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            merging.folding.resize(0)
            return false if not meet(merging, kept, merged)
            while merging.folding.count > 0 |merging| -> true:
                into, edge = (merging.folding[merging.folding.count - 2], merging.folding[merging.folding.count - 1])
                if edge < 0:
                    merging.folding.resize(merging.folding.count - 2)
                    continue
                merging.folding[merging.folding.count - 1] <- merging.tree.edges.after[edge]
                symbol, target = (merging.tree.edges.symbols[edge], merging.tree.edges.nodes[edge])
                known: i64 = HistoryTrees::edge(&merging.tree, into, symbol)
                if known >= 0:
                    return false if not meet(merging, merging.tree.edges.nodes[known], target)
                else:
                    merging.undo.extend([into, merging.tree.edges.symbols.count.i64(), 0])
                    HistoryTrees::attach(&merging.tree, into, symbol, target)

        # Takes back what the last fold changed, the latest first, and the evidence joined for it.
        def take_back(merging: mutable Merging&, rows: usize, values: usize) -> void can[Memory.Allocate, Abort.Panic]:
            while merging.undo.count > 0 |merging|:
                node, edge, before = (merging.undo[merging.undo.count - 3], merging.undo[merging.undo.count - 2], merging.undo[merging.undo.count - 1])
                merging.undo.resize(merging.undo.count - 3)
                if edge >= 0:
                    HistoryTrees::detach(&merging.tree, node)
                else:
                    merging.tree.known[node] <- before
            merging.tree.evidence.ends.resize(rows)
            merging.tree.evidence.values.resize(values)

        # Lets the nodes wait that a fold led states to.
        def settle(merging: mutable Merging&) -> void can[Memory.Allocate, Abort.Panic]:
            for change in 0..<merging.undo.count / 3 |merging|:
                node, edge = (merging.undo[3 * change], merging.undo[3 * change + 1])
                wait(merging, edge) if edge >= 0 and merging.state_of[node] >= 0
            merging.undo.resize(0)

        # Merges the node at a place into the first state that agrees with it, or makes it a state.
        def place_node(merging: mutable Merging&, place: i64) -> void can[Memory.Allocate, Abort.Panic]:
            edge, node = (merging.edge_to[place], merging.nodes[place])
            rows, values = (merging.tree.evidence.ends.count, merging.tree.evidence.values.count)
            for state in 0..<merging.states.count |merging|:
                merging.tree.edges.nodes[edge] <- merging.states[state]
                if fold(merging, merging.states[state], node):
                    settle(merging)
                    return
                merging.tree.edges.nodes[edge] <- node
                take_back(merging, rows, values)
            add_state(merging, node)

        def merged(merging: mutable Merging&) -> void can[Memory.Allocate, Abort.Panic]:
            add_state(merging, 0)
            while merging.waiting.count > 0 |merging|:
                place_node(merging, next_waiting(merging))

        # What the evidence at a node answers, or 0.
        def answer(tree: HistoryTree&, node: i64) -> i64 can[Abort.Panic]:
            Evidence::chosen(&tree.evidence, tree.known[node]) if tree.known[node] >= 0 else 0

        def moves_of(merging: Merging&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for state, node in merging.states.enumerate() |moves: darray[i64] = []| -> moves:
                while at >= 0 |moves, at: i64 = merging.tree.first[node]|:
                    moves.extend([state.i64(), merging.tree.edges.symbols[at], merging.state_of[merging.tree.edges.nodes[at]]])
                    at <- merging.tree.edges.after[at]

    public:
        # The machine that merging the histories leaves: the moves of each state in the order of its edges.
        def machine_of(tree: HistoryTree&) -> FinishedMachine can[Memory.Allocate, Abort.Panic]:
            merging: mutable Merging = merging_of(tree)
            _ = |merging|
                merged(&merging)
            region memory(4096)
            FinishedMachine{memory: move memory, moves: moves_of(&merging).clone(), answers: [answer(&merging.tree, node) for node in merging.states]}
