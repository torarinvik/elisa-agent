"""
Plans that branch on what is seen (THEORY §89.2): an action, then a plan for each outcome it may show, valued by looking
some steps ahead with the program's value of the belief at the horizon. A plan is a node, and equal beliefs with as many
steps to go are one node, which is kept for the plans to come.
"""
include "./showing.elisa.inc"

@intrinsic("elisa.f64_to_bits")
extern weight_bits(value: f64) -> u64

struct BranchNodes:
    depths: mutable darray[i64]
    # The belief of each node ends here in the places and weights.
    ends: mutable darray[i64]
    places: mutable darray[usize]
    weights: mutable darray[f64]
    # The row of a node's first action, or -1 before its actions were tried.
    rows: mutable darray[i64]
    # The best action, None for a plan that does nothing, or Open before it is known.
    best: mutable darray[i64]
    worths: mutable darray[f64]
    # The question that last listed a node, the first node of each belief's hash, and the next one of the same.
    marks: mutable darray[i64]
    firsts: mutable NumberMap
    next: mutable darray[i64]

# What each action tried pays, and where its outcomes lead.
struct BranchEdges:
    rewards: mutable darray[f64]
    ends: mutable darray[i64]
    outcomes: mutable darray[i64]
    chances: mutable darray[f64]
    children: mutable darray[i64]

struct Branches:
    memory: owned region
    actions: i64
    budget: i64
    discount: f64
    # The places weighed by the actions tried.
    calls: mutable i64
    # Whether a plan is being made. A program that has the plans by address could ask for another from within its answer.
    busy: mutable bool
    moves: mutable ShownMoves @memory
    split: mutable SplitBelief @memory
    held: mutable HeldBelief @memory
    nodes: mutable BranchNodes @memory
    edges: mutable BranchEdges @memory
    listed: mutable darray[i64] @memory
    terms: mutable darray[f64] @memory
    question: mutable i64

module BranchPlans:
    public:
        const None: i64 = -1
        const Open: i64 = -2

    private:
        const Mixer: u64 = 0x9E3779B97F4A7C15
        const Spreader: u64 = 0xBF58476D1CE4E5B9

        def start(ends: view[i64], row: i64) -> i64 can[Abort.Panic]:
            requires row >= 0
            ends[row - 1] if row > 0 else 0

        # A number of the held belief and the steps to go that does not depend on the order of the places.
        def hash_of(held: HeldBelief&, depth: i64) -> i64 can[Abort.Panic]:
            for place, number in held.places.enumerate() |mixed: u64 = depth.u64() * Mixer| -> (mixed >> 1).i64():
                word: u64 = (number.u64() + 1) * Mixer ^ (weight_bits(held.weights[place] + 0.0) * Spreader)
                mixed <- mixed + (word ^ (word >> 29)) * Spreader

        def same(nodes: BranchNodes&, held: HeldBelief&, node: i64, depth: i64) -> bool can[Abort.Panic]:
            requires node >= 0
            return false if nodes.depths[node] != depth or nodes.ends[node] - start(nodes.ends[:], node) != held.places.count.i64()
            for entry in start(nodes.ends[:], node)..<nodes.ends[node] |alike: bool = true| -> alike:
                alike <-
                    slot: i64 = NumberMaps::found(&held.slots, nodes.places[entry].i64(), -1)
                    slot >= 0 and held.weights[slot] == nodes.weights[entry]
                break if not alike

        # The node of the held belief with some steps to go, made if there is none.
        def node_of(nodes: mutable BranchNodes&, held: HeldBelief&, depth: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            made: i64 = nodes.depths.count.i64()
            _ = |nodes|
                key: i64 = hash_of(held, depth)
                while node >= 0 |node: i64 = NumberMaps::found(&nodes.firsts, key, -1)|:
                    return node if same(nodes, held, node, depth)
                    node <- nodes.next[node]
                nodes.next.push(NumberMaps::found(&nodes.firsts, key, -1))
                NumberMaps::put(&nodes.firsts, key, made)
            nodes.places.extend(held.places[:])
            nodes.weights.extend(held.weights[:])
            nodes.ends.push(nodes.places.count.i64())
            nodes.depths.push(depth)
            nodes.rows.push(-1)
            nodes.best.push(Open)
            nodes.worths.push(0.0)
            nodes.marks.push(-1)
            made

        # Tries an action at a node, which costs a call for each place that it weighs.
        def attempt(branches: mutable Branches&, node: i64, act: i64) -> void error[BranchingError] can[BranchingWorld, Memory.Allocate, Abort.Panic]:
            requires node >= 0
            _ = |branches|
                first: i64 = start(branches.nodes.ends[:], node)
                last: i64 = branches.nodes.ends[node]
                for weight in branches.nodes.weights[first:last] |branches|:
                    branches.calls <- branches.calls + 1 if weight > 0.0 else branches.calls
                raise BranchingError.Exhausted if branches.calls > branches.budget
                try ShownBeliefs::split_by(&branches.split, &branches.moves, branches.nodes.places[first:last], branches.nodes.weights[first:last], act)
            for group in 0..<branches.split.groups.count.i64() |branches|:
                ShownBeliefs::gather(&branches.held, &branches.split, &branches.moves, group)
                branches.edges.children.push(node_of(&branches.nodes, &branches.held, branches.nodes.depths[node] - 1))
                branches.edges.outcomes.push(branches.split.groups[group].outcome)
                branches.edges.chances.push(branches.split.groups[group].chance)
            branches.edges.rewards.push(branches.split.reward)
            branches.edges.ends.push(branches.edges.children.count.i64())

        def expand(branches: mutable Branches&, node: i64) -> void error[BranchingError] can[BranchingWorld, Memory.Allocate, Abort.Panic]:
            row: i64 = branches.edges.ends.count.i64()
            for act in 0..<branches.actions |branches|:
                try attempt(branches, node, act)
            branches.nodes.rows[node] <- row

        def list(branches: mutable Branches&, node: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if branches.nodes.best[node] != Open or branches.nodes.marks[node] == branches.question
            branches.nodes.marks[node] <- branches.question
            branches.listed.push(node)

        # Lists the plans that a node's worth rests on.
        def follow(branches: mutable Branches&, node: i64) -> void error[BranchingError] can[BranchingWorld, Memory.Allocate, Abort.Panic]:
            return if branches.nodes.depths[node] == 0
            if branches.nodes.rows[node] < 0:
                try expand(branches, node)
            for edge in start(branches.edges.ends[:], branches.nodes.rows[node])..<branches.edges.ends[branches.nodes.rows[node] + branches.actions - 1] |branches|:
                list(branches, branches.edges.children[edge])

        def at_horizon(branches: mutable Branches&, node: i64) -> void error[BranchingError] can[BranchingHorizon, Abort.Panic]:
            branches.nodes.worths[node] <-
                first: i64 = start(branches.nodes.ends[:], node)
                try BranchingHorizon.worth(branches.nodes.places[first:branches.nodes.ends[node]], branches.nodes.weights[first:branches.nodes.ends[node]])
            branches.nodes.best[node] <- None

        def row_worth(branches: mutable Branches&, row: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            requires row >= 0
            branches.terms.resize(0)
            for edge in start(branches.edges.ends[:], row)..<branches.edges.ends[row] |branches|:
                branches.terms.push(branches.edges.chances[edge] * branches.nodes.worths[branches.edges.children[edge]])
            branches.edges.rewards[row] + branches.discount * ExactSum::of(branches.terms[:])

        # Settles a node whose further plans are settled: the first action of greatest worth.
        def settle(branches: mutable Branches&, node: i64) -> void error[BranchingError] can[BranchingHorizon, Memory.Allocate, Abort.Panic]:
            if branches.nodes.depths[node] == 0:
                try at_horizon(branches, node)
                return
            best, worth =
                for act in 0..<branches.actions |branches, best: i64 = None, worth: f64 = -1.0 / 0.0| -> (best, worth):
                    found: f64 = row_worth(branches, branches.nodes.rows[node] + act)
                    if found > worth:
                        best <- act
                        worth <- found
            branches.nodes.worths[node] <- worth
            branches.nodes.best[node] <- best

    public:
        def opened(actions: i64, budget: i64, discount: f64) -> Branches error[BranchingError] can[Memory.Allocate, Abort.Panic]:
            raise BranchingError.Malformed if actions < 1 or actions > ShownBeliefs::Most or budget < 1 or not (discount > 0.0 and discount <= 1.0)
            region memory(4096)
            Branches{memory: move memory, actions: actions, budget: budget, discount: discount, calls: 0, busy: false, moves: ShownBeliefs::moves(), split: ShownBeliefs::split(), held: ShownBeliefs::held(), nodes: BranchNodes{depths: [], ends: [], places: [], weights: [], rows: [], best: [], worths: [], marks: [], firsts: NumberMaps::empty(), next: []}, edges: BranchEdges{rewards: [], ends: [], outcomes: [], chances: [], children: []}, listed: [], terms: [], question: 0}

        # The node of the best plan from a belief, looking some steps ahead.
        def planned(branches: mutable Branches&, places: view[usize], weights: view[f64], depth: i64) -> i64 error[BranchingError] can[BranchingWorld, BranchingHorizon, Memory.Allocate, Abort.Panic]:
            raise BranchingError.Malformed if branches.busy or depth < 0 or depth > ShownBeliefs::Most
            branches.busy <- true
            defer block:
                branches.busy <- false
            try ShownBeliefs::take(&branches.held, places, weights)
            root: i64 = node_of(&branches.nodes, &branches.held, depth)
            branches.question <- branches.question + 1
            branches.listed.resize(0)
            list(branches, root)
            while listed < branches.listed.count |branches, listed: usize = 0|:
                try follow(branches, branches.listed[listed])
                listed <- listed + 1
            # The list has a node before the plans that its worth rests on.
            for back in 1..=branches.listed.count |branches|:
                try settle(branches, branches.listed[branches.listed.count - back])
            root

        # The edges of the best action of a settled node, each an outcome with a chance and a plan, as first and end.
        def shown_after(branches: Branches&, node: i64) -> (first: i64, end: i64) can[Abort.Panic]:
            requires node >= 0 and node < branches.nodes.best.count.i64()
            return (0, 0) if branches.nodes.best[node] < 0
            row: i64 = branches.nodes.rows[node] + branches.nodes.best[node]
            (start(branches.edges.ends[:], row), branches.edges.ends[row])

        # What following a policy from a belief is worth: in each world weighed it acts on the belief that it would then
        # hold, narrowed by what it sees.
        def followed(places: view[usize], weights: view[f64], steps: i64, discount: f64) -> f64 error[BranchingError] can[BranchingWorld, BranchingPolicy, Memory.Allocate, Abort.Panic]:
            raise BranchingError.Malformed if steps < 0 or places.len != weights.len
            moves: mutable ShownMoves = ShownBeliefs::moves()
            split: mutable SplitBelief = ShownBeliefs::split()
            held: mutable HeldBelief = ShownBeliefs::held()
            for entry, place in places.enumerate() |moves, split, held, total: f64 = 0.0| -> total:
                continue if not (weights[entry] > 0.0)
                try ShownBeliefs::take(&held, places, weights)
                total <- total + weights[entry] * (try followed_in(&moves, &split, &held, place, steps, discount))

    private:
        def followed_in(moves: mutable ShownMoves&, split: mutable SplitBelief&, held: mutable HeldBelief&, place: usize, steps: i64, discount: f64) -> f64 error[BranchingError] can[BranchingWorld, BranchingPolicy, Memory.Allocate, Abort.Panic]:
            for _ in 0..<steps |moves, split, held, here: usize = place, worth: f64 = 0.0, factor: f64 = 1.0| -> worth:
                break if held.places.count == 0
                act: i64 = (try BranchingPolicy.action(held.places[:], held.weights[:])).i64()
                row: i64 = try ShownBeliefs::row(moves, here, act)
                here <- moves.told[row].leads
                worth <- worth + factor * moves.told[row].paid
                factor <- factor * discount
                before: HeldBelief = HeldBelief{places: held.places.clone(), weights: held.weights.clone(), slots: NumberMaps::empty()}
                try ShownBeliefs::narrow(held, split, moves, before.places[:], before.weights[:], act, moves.told[row].outcome.i64())
