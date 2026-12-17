"""
Answers many shallow requests over one library in one call (THEORY §2.19). For each request
Elisa grounds and installs the scoped graph, expands input positions where some scope
supplies a type that an instance takes twice, finds the first declaration-order witness at
the first feasible depth, and writes it as an encoded plan.

An encoded plan lists its nodes in dependency order. A given is -1, its position or -1, and
its type's word count and words. A map is -2, its body's node, its source's node, and its
element type's word count and words. An application is its rule, its slot and argument
counts, the nodes of its slot children and then of its arguments, and its grounded record
after the rule: that record's word count, then each variable's word count and words in the
rule's variable order, then the input terms. The plan's last word names
its root node. A request without a plan writes no words.
"""

# The library every request of a batch shares, encoded as Specialize::ground reads it.
struct ScopedLibrary:
    arities: view[i64]
    program: view[i64]
    ends: view[i64]
    slots: SlotPatterns
    sequence: i64
    charges: RuleCharges

# The requests: request r gives the types `givens[given_ends[r - 1]:given_ends[r]]` and asks
# for the type `goals[goal_ends[r - 1]:goal_ends[r]]`, each type spelled in prefix words.
struct ScopedRequests:
    givens: view[i64]
    given_ends: view[i64]
    goals: view[i64]
    goal_ends: view[i64]

# A batch's bounds: grounding words and graph cells (as Specialize::install_scoped uses
# them), position-graph cells and decision cells; and its fuels: how deep scopes are
# grounded and how deep a witness is searched.
struct BatchLimits:
    words: i64
    cells: i64
    positions: i64
    decisions: i64
    grounding: i64
    depth: i64

# The buffers one installation writes, kept from request to request.
struct InstallBuffers:
    pool: mutable darray[i64]
    records: mutable darray[i64]
    grounded: mutable darray[i64]
    layout: mutable darray[i64]
    given: mutable darray[u8]
    origins: mutable darray[i64]
    outputs: mutable darray[i64]
    splits: mutable darray[i64]
    ends: mutable darray[i64]
    inputs: mutable darray[i64]
    prices: mutable darray[f64]
    fixed: mutable darray[f64]
    rates: mutable darray[f64]

# The buffers the position graph writes, kept from request to request.
struct PositionBuffers:
    vertices: mutable darray[i64]
    given: mutable darray[u8]
    positions: mutable darray[i64]
    targets: mutable darray[i64]
    origins: mutable darray[i64]
    boundaries: mutable darray[i64]
    children: mutable darray[i64]
    claims: mutable darray[i64]
    generations: mutable darray[i64]

# A request's installed graph, as the layout sizes the buffers' columns.
struct RequestGraph:
    types: i64
    given: view[u8]
    outputs: view[i64]
    splits: view[i64]
    ends: view[i64]
    inputs: view[i64]
    origins: view[i64]
    scope_ends: view[i64]
    supplied: view[i64]

# A request's layout words and where its parts start (see scoped_install.elisa.inc).
struct PlacedLayout:
    words: view[i64]
    types: i64
    goal_at: i64
    instance_at: i64
    instances: i64
    scope_at: i64
    scopes: i64
    supplied: i64

# The graph a witness was found in: the installed one, or its position graph.
struct SearchedGraph:
    positional: bool
    types: i64
    # Each position-graph vertex's installed vertex and position, each rule's installed rule.
    vertices: view[i64]
    positions: view[i64]
    origins: view[i64]

# Where the plans go: words, each request's end among them, each request's status.
struct PlanColumns:
    words: mutable view[i64]
    ends: mutable view[i64]
    statuses: mutable view[i64]

module ScopedBatch:
    private:
        def request_span(values: view[i64], ends: view[i64], request: i64) -> view[i64] can[Abort.Panic]:
            requires request >= 0 and request.usize() < ends.len
            values[(ends[request - 1] if request > 0 else 0):ends[request]]

        def zeros(count: i64) -> darray[i64] can[Memory.Allocate]:
            [0 for _ in 0..<count]

        def real_zeros(count: i64) -> darray[f64] can[Memory.Allocate]:
            [0.0 for _ in 0..<count]

        def byte_zeros(count: i64) -> darray[u8] can[Memory.Allocate]:
            [0.u8() for _ in 0..<count]

        def install_buffers(words: i64, cells: i64) -> InstallBuffers can[Memory.Allocate]:
            InstallBuffers{pool: zeros(words), records: zeros(words), grounded: zeros(words), layout: zeros(words), given: byte_zeros(cells), origins: zeros(cells), outputs: zeros(cells), splits: zeros(cells), ends: zeros(cells), inputs: zeros(cells), prices: real_zeros(cells), fixed: real_zeros(cells), rates: real_zeros(cells)}

        def position_buffers(cells: i64) -> PositionBuffers can[Memory.Allocate]:
            PositionBuffers{vertices: zeros(cells), given: byte_zeros(cells), positions: zeros(cells), targets: zeros(cells), origins: zeros(cells), boundaries: zeros(cells), children: zeros(cells), claims: zeros(cells), generations: zeros(cells)}

        # A status for each error: its place in PlanningError, counted from one.
        def status_of(failure: PlanningError) -> i64:
            match failure:
                PlanningError.InvalidGraph: 1
                PlanningError.InvalidWorkspace: 2
                PlanningError.InvalidCost: 3
                PlanningError.ResourceLimit: 4
                PlanningError.RequiresScope: 5
                PlanningError.Unsupported: 6
                PlanningError.DecisionLimit: 7

        # The request's scoped graph in `buffers`, which grow until it fits or reach the limits.
        def installed(library: ScopedLibrary, givens: view[i64], goal: view[i64], limits: BatchLimits, buffers: mutable InstallBuffers) -> (buffers: InstallBuffers, layout: ScopedLayout) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            words: i64 = buffers.pool.count.i64()
            cells: i64 = buffers.outputs.count.i64()
            outcome: ScopedLayout error[PlanningError] = Specialize::install_scoped(library.arities, library.program, library.ends, library.slots, library.sequence, givens, goal, limits.grounding, library.charges, buffers.pool[0:words], buffers.records[0:words], buffers.grounded[0:words], buffers.given[0:cells], GraphColumns{origins: buffers.origins[0:cells], outputs: buffers.outputs[0:cells], splits: buffers.splits[0:cells], ends: buffers.ends[0:cells], inputs: buffers.inputs[0:cells], prices: buffers.prices[0:cells], fixed: buffers.fixed[0:cells], rates: buffers.rates[0:cells]}, buffers.layout[0:words])
            catch outcome:
                layout:
                    (buffers, layout)
                PlanningError.ResourceLimit if words < limits.words or cells < limits.cells:
                    try installed(library, givens, goal, limits, install_buffers(min(2 * words, limits.words), min(2 * cells, limits.cells)))
                error failure:
                    raise failure

        # The request's position graph in `buffers`, which grow until it fits or reach the limit.
        def expanded(graph: RequestGraph, generations: view[i64], limit: i64, buffers: mutable PositionBuffers) -> (buffers: PositionBuffers, expansion: Expansion) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            cells: i64 = buffers.vertices.count.i64()
            outcome: Expansion error[PlanningError] = Positions::expand(graph.types, graph.scope_ends, graph.supplied, graph.outputs[0:0], graph.outputs, graph.splits, graph.ends, graph.inputs, buffers.vertices[0:cells], buffers.given[0:cells], buffers.positions[0:cells], buffers.targets[0:cells], buffers.origins[0:cells], buffers.boundaries[0:cells], buffers.children[0:cells], buffers.claims[0:cells], generations, buffers.generations[0:cells], graph.given[0:0])
            catch outcome:
                expansion:
                    (buffers, expansion)
                PlanningError.ResourceLimit if cells < limit:
                    try expanded(graph, generations, limit, position_buffers(min(2 * cells, limit)))
                error failure:
                    raise failure

        # Where the parts of a one-goal request's layout start.
        def placed(words: view[i64], layout: ScopedLayout) -> PlacedLayout:
            goal_at: i64 = layout.types + 1 + layout.type_words
            PlacedLayout{words: words, types: layout.types, goal_at: goal_at, instance_at: goal_at + 1, instances: layout.instances, scope_at: goal_at + 1 + 2 * layout.instances, scopes: layout.scopes, supplied: layout.supplied}

        # The installed graph's columns in `buffers`, as the layout sizes them.
        def installed_graph(buffers: InstallBuffers&, layout: ScopedLayout, place: PlacedLayout) -> RequestGraph can[Abort.Panic]:
            RequestGraph{types: layout.types, given: buffers.given[0:layout.types * layout.scopes], outputs: buffers.outputs[0:layout.rules], splits: buffers.splits[0:layout.rules], ends: buffers.ends[0:layout.rules], inputs: buffers.inputs[0:layout.ports], origins: buffers.origins[0:layout.rules], scope_ends: place.words[place.scope_at:place.scope_at + place.scopes], supplied: place.words[place.scope_at + place.scopes:place.scope_at + place.scopes + place.supplied]}

        # Each installed rule's generation: the registration of the declaration it applies.
        def base_generations(graph: RequestGraph, registrations: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            result: mutable darray[i64] = zeros(graph.outputs.len.i64())
            try Shallow::generations(graph.given, graph.outputs, graph.ends, graph.inputs, registrations, graph.origins, registrations[0:0], registrations[0:0], result[0:result.count])
            result

        # `encoded` followed by the word count and words of installed type `number`.
        def with_type(encoded: mutable darray[i64], place: PlacedLayout, number: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            encoded <- encoded.push(place.words[number + 1] - place.words[number])
            encoded <- encoded.extend(place.words[place.types + 1 + place.words[number]:place.types + 1 + place.words[number + 1]])
            encoded

        # `encoded` followed by `children`, then the grounded record at `start` after its rule.
        def with_record(encoded: mutable darray[i64], children: view[i64], grounded: view[i64], start: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires start >= 0 and start.usize() < grounded.len
            encoded <- encoded.extend(children)
            encoded <- encoded.push(grounded[start] - 1)
            encoded <- encoded.extend(grounded[start + 2:start + 1 + grounded[start]])
            encoded

        # A given node: its position, or -1, and its type.
        def given_node(node: i64, searched: SearchedGraph, place: PlacedLayout) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            vertex: i64 = searched.vertices[node] if searched.positional else node
            with_type([-1, searched.positions[node] if searched.positional else -1], place, vertex % place.types)

        # A map node, or an application node with its binding (see the start of this file).
        def rule_node(rule: i64, children: view[i64], searched: SearchedGraph, graph: RequestGraph, place: PlacedLayout, grounded: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            base: i64 = searched.origins[rule] if searched.positional else rule
            declaration: i64 = graph.origins[base]
            if declaration < 0:
                with_type([-2, children[0], children[1]], place, -1 - declaration)
            else:
                start: i64 = place.words[place.instance_at + declaration]
                slots: i64 = graph.splits[base] - (graph.ends[base - 1] if base > 0 else 0)
                with_record([place.words[place.instance_at + place.instances + declaration] - 1, slots, children.len.i64() - slots], children, grounded, start)

        # The plan the records of Shallow::plan describe, encoded (see the start of this file),
        # or nothing when they hold none.
        def encoded_plan(records: view[i64], searched: SearchedGraph, graph: RequestGraph, place: PlacedLayout, grounded: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            return [] if records.len == 0
            encoded, root =
                while cursor < records.len.i64() and root < 0 |cursor: mutable i64 = 0, encoded: mutable darray[i64] = [], root: mutable i64 = -1| -> (encoded, root):
                    raise PlanningError.InvalidGraph if cursor + 2 > records.len.i64()
                    arity: i64 = records[cursor + 1]
                    raise PlanningError.InvalidGraph if cursor + 2 + max(arity, 1) > records.len.i64()
                    if arity < 0:
                        root <- records[cursor + 2]
                    elif records[cursor] < 0:
                        encoded.extend(given_node(-1 - records[cursor], searched, place))
                    else:
                        encoded.extend(rule_node(records[cursor], records[cursor + 2:cursor + 2 + arity], searched, graph, place, grounded))
                    cursor <- cursor + 2 + (1 if arity < 0 else arity)
            raise PlanningError.InvalidGraph if root < 0
            encoded.push(root)
            encoded

        # The request's first witness, encoded, with the buffers it grew.
        def answered(library: ScopedLibrary, givens: view[i64], goal: view[i64], limits: BatchLimits, install: mutable InstallBuffers, positions: mutable PositionBuffers) -> (install: InstallBuffers, positions: PositionBuffers, plan: darray[i64]) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            rebind install, layout: ScopedLayout =
                try installed(library, givens, goal, limits, install)
            place: PlacedLayout = placed(install.layout[0:install.layout.count], layout)
            graph: RequestGraph = installed_graph(&install, layout, place)
            generations: darray[i64] = try base_generations(graph, place.words[place.instance_at + place.instances:place.scope_at])
            if layout.repeated_supplied:
                rebind positions, expansion: Expansion =
                    try expanded(graph, generations[0:generations.count], limits.positions, positions)
                records: darray[i64] = try Shallow::plan(graph.outputs[0:0], positions.given[0:expansion.vertices], positions.targets[0:expansion.rules], positions.boundaries[0:expansion.rules], positions.children[0:expansion.ports], place.words[place.goal_at], limits.depth, limits.decisions)
                (install, positions, try encoded_plan(records[0:records.count], SearchedGraph{positional: true, types: layout.types, vertices: positions.vertices[0:expansion.vertices], positions: positions.positions[0:expansion.vertices], origins: positions.origins[0:expansion.rules]}, graph, place, install.grounded[0:install.grounded.count]))
            else:
                records: darray[i64] = try Shallow::plan(graph.outputs[0:0], graph.given, graph.outputs, graph.ends, graph.inputs, place.words[place.goal_at], limits.depth, limits.decisions)
                (install, positions, try encoded_plan(records[0:records.count], SearchedGraph{positional: false, types: layout.types, vertices: graph.outputs[0:0], positions: graph.outputs[0:0], origins: graph.outputs[0:0]}, graph, place, install.grounded[0:install.grounded.count]))

    public:
        # Answers the requests from `first` on, writing each one's plan, end and status, and
        # gives the first request it did not answer: the count when all fit, or the one whose
        # plan did not fit in the words left.
        def shallow(library: ScopedLibrary, requests: ScopedRequests, limits: BatchLimits, first: i64, plans: mutable PlanColumns) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            count: i64 = requests.given_ends.len.i64()
            raise PlanningError.InvalidWorkspace if requests.goal_ends.len.i64() != count or plans.ends.len.i64() != count or plans.statuses.len.i64() != count or first < 0 or first > count
            raise PlanningError.InvalidWorkspace if limits.words <= 0 or limits.cells <= 0 or limits.positions <= 0 or limits.decisions <= 0 or limits.grounding < 0 or limits.depth < 0
            while request < count and not full |request: mutable i64 = first, written: mutable i64 = (plans.ends[first - 1] if first > 0 else 0), full: mutable bool = false, install: mutable InstallBuffers = install_buffers(min(256, limits.words), min(256, limits.cells)), positions: mutable PositionBuffers = position_buffers(min(256, limits.positions)), plans| -> request:
                words, cells, position_cells = (install.pool.count.i64(), install.outputs.count.i64(), positions.vertices.count.i64())
                rebind install, positions, plan: darray[i64], status: i64 =
                    catch answered(library, request_span(requests.givens, requests.given_ends, request), request_span(requests.goals, requests.goal_ends, request), limits, install, positions):
                        answer:
                            (answer.install, answer.positions, answer.plan, 0)
                        error failure:
                            (install_buffers(words, cells), position_buffers(position_cells), [], status_of(failure))
                full <- written + plan.count.i64() > plans.words.len.i64()
                if not full:
                    for place, word in plan.enumerate() |plans|:
                        plans.words[written + place.i64()] <- word
                    written <- written + plan.count.i64()
                    plans.ends[request] <- written
                    plans.statuses[request] <- status
                    request += 1
