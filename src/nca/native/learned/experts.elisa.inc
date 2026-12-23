"""
Adds experts that are made of others to a catalog, as composites (THEORY §36).
"""
include "./steps.elisa.inc"
include "./work.elisa.inc"

module LearnedExperts:
    private:
        struct Extent:
            operations: usize
            tables: usize
            numbers: usize
            bases: usize

        def extent(state: LearnedState&) -> Extent:
            Extent{operations: state.operations.count, tables: state.tables.count, numbers: state.numbers.count, bases: state.bases.count}

        # Forgets what was kept since.
        def forget(state: mutable LearnedState&, before: Extent) -> void can[Memory.Allocate, Abort.Panic]:
            while state.operations.count > before.operations |state|:
                _ = state.operations.pop()
            while state.tables.count > before.tables |state|:
                _ = state.tables.pop()
            while state.bases.count > before.bases |state|:
                _ = state.bases.pop()
            state.numbers.resize(before.numbers)

        # Keeps an operation under a number that the catalog gives out. Should the expert be refused, nobody has the number.
        def operation(state: mutable LearnedState&, catalog: mutable CatalogState&, work: LearnedOperation) -> OperationNumber can[Memory.Allocate, Abort.Panic]:
            number: OperationNumber = Catalogs::operation(catalog)
            NumberMaps::put(&state.places_of_operations, number.number, state.operations.count.i64())
            state.operations.push(work)
            number

        # Keeps where keys lead, and gives the place of the table.
        def table(state: mutable LearnedState&, keys: view[ValueKey], targets: view[usize]) -> usize error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            requires keys.len == targets.len
            _ = |state|
                map: mutable NumberMap = NumberMaps::empty()
                for place, key in keys.enumerate() |map|:
                    raise LearnedError.Twice(key) if NumberMaps::holds(&map, key.number.i64())
                    NumberMaps::put(&map, key.number.i64(), targets[place].i64())
                state.tables.push(map)
            state.tables.count - 1

        def label_table(state: mutable LearnedState&, labels: view[Keyed[ValueKey]]) -> usize error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            keys: darray[ValueKey] = [label.key for label in labels]
            targets: darray[usize] = [label.target.number for label in labels]
            try table(state, keys[:], targets[:])

        # A table of ways from one on, in the order of the keys.
        def way_table(state: mutable LearnedState&, keys: view[ValueKey]) -> usize error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            ways: darray[usize] = [place + 1 for place in 0..<keys.len]
            try table(state, keys, ways[:])

        # Keeps finite numbers and gives where they begin.
        def numbers(state: mutable LearnedState&, values: view[f64]) -> usize error[LearnedError] can[Memory.Allocate]:
            raise LearnedError.Numbers if not Vectors::finite(values)
            first: usize = state.numbers.count
            state.numbers.extend(values)
            first

        def rising(cuts: view[f64]) -> bool can[Abort.Panic]:
            all place in 1..<cuts.len where cuts[place - 1] < cuts[place]

        def products(state: mutable LearnedState&, dimension: usize, degree: usize, most: usize) -> LearnedOperation error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            raise LearnedError.Numbers if degree == 0 or most == 0
            catch MonomialBases::upto(dimension, degree, most):
                basis: state.bases.push(basis)
                error _: raise LearnedError.Numbers
            LearnedOperation.Products(dimension, state.bases.count - 1)

        def kept_work(state: mutable LearnedState&, work: LearnedWork) -> LearnedOperation error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            match work:
                LearnedWork.Table(labels, otherwise): LearnedOperation.Table((try label_table(state, labels[:])), otherwise)
                LearnedWork.Products(dimension, degree, most): try products(state, dimension, degree, most)
                LearnedWork.Projection(direction): LearnedOperation.Projection((try numbers(state, direction[:])), direction.count)
                LearnedWork.Cuts(cuts):
                    raise LearnedError.Numbers if not rising(cuts[:])
                    LearnedOperation.Cuts((try numbers(state, cuts[:])), cuts.count)
                LearnedWork.Nearest(dimension, centers):
                    raise LearnedError.Numbers if dimension == 0 or centers.count == 0 or centers.count % dimension != 0
                    LearnedOperation.Nearest(dimension, (try numbers(state, centers[:])), centers.count)

        # Every node but the first is the child of one before it, and of that one alone.
        def checked_nodes(nodes: view[DecisionNode], features: usize) -> void error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            raise LearnedError.Node(0) if nodes.len == 0
            for place, node in nodes.enumerate() |led: mutable darray[bool] = [first == 0 for first in 0..<nodes.len]|:
                raise LearnedError.Node(place) if not led[place]
                if node is DecisionNode.Asks(feature, answer, children):
                    raise LearnedError.Node(place) if feature >= features
                    for child in children |led|:
                        raise LearnedError.Node(place) if child.target <= place or child.target >= nodes.len or led[child.target]
                        led[child.target] <- true

        def node_steps(state: mutable LearnedState&, catalog: mutable CatalogState&, node: DecisionNode) -> TreeSteps error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            match node:
                DecisionNode.Asks(feature, answer, children):
                    choice: OperationNumber = |state, catalog|
                        keys: darray[ValueKey] = [child.key for child in children]
                        operation(state, catalog, LearnedOperation.Way(try way_table(state, keys[:])))
                    places: darray[usize] = [child.target for child in children]
                    TreeSteps.Asks(feature, choice, operation(state, catalog, LearnedOperation.Answer(answer)), places)
                DecisionNode.Gives(answer): TreeSteps.Gives(operation(state, catalog, LearnedOperation.Answer(answer)))

        # The steps of an expert, whose tables and numbers are kept.
        def written(state: mutable LearnedState&, catalog: mutable CatalogState&, arity: i64, expert: Learned) -> WrittenSteps error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            match expert:
                Learned.Decoded(feature, head): LearnedSteps::decoded(arity, feature, head)
                Learned.Measured(measurement, work): LearnedSteps::measured(arity, measurement, operation(state, catalog, (try kept_work(state, work))))
                Learned.Applied(work): LearnedSteps::applied(operation(state, catalog, (try kept_work(state, work))))
                Learned.Joint(left, right): LearnedSteps::joint(arity, left, right, operation(state, catalog, LearnedOperation.Pair))
                Learned.Corrected(incumbent, feature, labels):
                    labelled: usize = try label_table(state, labels[:])
                    known: OperationNumber = operation(state, catalog, LearnedOperation.Known(labelled))
                    LearnedSteps::corrected(arity, incumbent, feature, known, operation(state, catalog, LearnedOperation.Found(labelled)))
                Learned.Regional(incumbent, feature, regions):
                    keys: darray[ValueKey] = [region.key for region in regions]
                    specialists: darray[ExpertNumber] = [region.target for region in regions]
                    LearnedSteps::regional(arity, incumbent, feature, specialists[:], operation(state, catalog, LearnedOperation.Way(try way_table(state, keys[:]))))
                Learned.Tree(features, nodes):
                    try checked_nodes(nodes[:], features.count)
                    steps: darray[TreeSteps] = [try node_steps(state, catalog, node) for node in nodes]
                    LearnedSteps::tree(arity, features[:], steps[:])

        # Whether all of these say what they do.
        def all_known(catalog: CatalogState&, experts: view[ExpertNumber]) -> bool can[Abort.Panic]:
            all expert in experts where Catalogs::effects(catalog, expert).known

        # What any of these may do, each effect once.
        def effects_of(catalog: CatalogState&, experts: view[ExpertNumber]) -> darray[EffectNumber] can[Memory.Allocate, Abort.Panic]:
            for expert in experts |effects: darray[EffectNumber] = []| -> effects:
                for effect_number in Catalogs::effects(catalog, expert).effects |effects|:
                    effects.push(effect_number) if not (any kept in effects where kept.number == effect_number.number)

        # What the dearest way through an expert costs.
        def cost_of(catalog: CatalogState&, expert: ExpertNumber) -> f64 can[Abort.Panic]:
            Catalogs::dearest(catalog, expert).funds

        def known(catalog: CatalogState&, experts: view[ExpertNumber]) -> void error[LearnedError] can[Abort.Panic]:
            for expert in experts:
                raise LearnedError.Refused(CatalogError.Unknown(expert)) if not Catalogs::has(catalog, expert)

        # The same with lists of its own.
        def copied(made: Learned) -> Learned can[Memory.Allocate, Abort.Panic]:
            match made:
                Learned.Decoded(feature, head): Learned.Decoded(feature, head)
                Learned.Measured(measurement, work): Learned.Measured(measurement, copied_work(work))
                Learned.Applied(work): Learned.Applied(copied_work(work))
                Learned.Joint(left, right): Learned.Joint(left, right)
                Learned.Corrected(incumbent, feature, labels): Learned.Corrected(incumbent, feature, labels.clone())
                Learned.Regional(incumbent, feature, regions): Learned.Regional(incumbent, feature, regions.clone())
                Learned.Tree(features, nodes): Learned.Tree(features.clone(), [copied_node(node) for node in nodes])

        def copied_node(node: DecisionNode) -> DecisionNode can[Memory.Allocate]:
            match node:
                DecisionNode.Asks(feature, answer, children): DecisionNode.Asks(feature, answer, children.clone())
                DecisionNode.Gives(answer): DecisionNode.Gives(answer)

        def copied_work(work: LearnedWork) -> LearnedWork can[Memory.Allocate]:
            match work:
                LearnedWork.Table(labels, otherwise): LearnedWork.Table(labels.clone(), otherwise)
                LearnedWork.Products(dimension, degree, most): LearnedWork.Products(dimension, degree, most)
                LearnedWork.Projection(direction): LearnedWork.Projection(direction.clone())
                LearnedWork.Cuts(cuts): LearnedWork.Cuts(cuts.clone())
                LearnedWork.Nearest(dimension, centers): LearnedWork.Nearest(dimension, centers.clone())

        def composed(state: mutable LearnedState&, catalog: mutable CatalogState&, made: Learned, price: Price) -> ExpertNumber error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            experts: darray[ExpertNumber] = parts(made)
            try known(catalog, experts[:])
            # What stands alone takes one value, and a tree without features takes none.
            arity: i64 = Catalogs::arity(catalog, experts[0]) if experts.count > 0 else (1 if made is Learned.Applied(work) else 0)
            steps: WrittenSteps = try written(state, catalog, arity, made)
            effects: darray[EffectNumber] = effects_of(catalog, experts[:])
            declared: DeclaredEffects = DeclaredEffects{known: all_known(catalog, experts[:]), effects: effects[:]}
            catch Catalogs::compose(catalog, arity, steps.steps[:], steps.operands[:], steps.targets[:], declared, price):
                number: number
                error reason: raise LearnedError.Refused(reason)

    public:
        # The experts that one is made of, the one that it stands in for first.
        def parts(expert: Learned) -> darray[ExpertNumber] can[Memory.Allocate]:
            match expert:
                Learned.Decoded(feature, head): [feature, head]
                Learned.Measured(measurement, work): [measurement]
                Learned.Applied(work): []
                Learned.Joint(left, right): [left, right]
                Learned.Corrected(incumbent, feature, labels): [incumbent, feature]
                Learned.Regional(incumbent, feature, regions):
                    for region in regions |experts: darray[ExpertNumber] = [incumbent, feature]| -> experts:
                        experts.push(region.target)
                Learned.Tree(features, nodes): features.clone()

        # Whether every node of a tree but the first is the child of one before it, of that one alone, and asks a feature that there is.
        def sound(nodes: view[DecisionNode], features: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            catch checked_nodes(nodes, features):
                _: true
                error _: false

        # What the dearest way from the first node on costs, where asking each feature costs so much. Children come after their
        # parents, as `add` checks.
        def tree_cost(features: view[f64], nodes: view[DecisionNode]) -> f64 can[Memory.Allocate, Abort.Panic]:
            costs: darray[f64] =
                for back in 0..<nodes.len |costs: darray[f64] = [0.0 for _ in nodes]| -> costs:
                    place: usize = nodes.len - 1 - back
                    if nodes[place] is DecisionNode.Asks(feature, answer, children):
                        costs[place] <- features[feature] + (max(most, costs[child.target]) for child in children with most: f64 = 0.0)
            costs[0]

        def none() -> LearnedParts can[Memory.Allocate]:
            region memory(4096)
            LearnedParts{memory: move memory, state: LearnedState{made: [], places: NumberMaps::empty(), operations: [], places_of_operations: NumberMaps::empty(), tables: [], numbers: [], bases: []}}

        # Adds an expert made of others that the catalog has, or changes nothing where it is refused. It takes what its parts
        # take and may do what any of them may; where one does not say what it does, neither does it.
        def add(learned: mutable LearnedParts&, catalog: mutable CatalogState&, made: Learned, price: Price) -> ExpertNumber error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            before: Extent = extent(&learned.state)
            catch composed(&learned.state, catalog, made, price):
                number:
                    NumberMaps::put(&learned.state.places, number.number, learned.state.made.count.i64())
                    learned.state.made.push(copied(made))
                    number
                error reason:
                    forget(&learned.state, before)
                    raise reason

        # What was noted for a number, or null.
        def noted(notes: NumberMap&, number: i64) -> i64? can[Abort.Panic]:
            place: i64 = NumberMaps::found(notes, number, -1)
            place if place >= 0 else null

        # How an expert is made, or null for one that was not added here.
        def made(learned: LearnedParts&, expert: ExpertNumber) -> Learned? can[Memory.Allocate, Abort.Panic]:
            requires expert.number >= 0
            place: i64 = get noted(&learned.state.places, expert.number) else return null
            learned.state.made[place]

        # What the dearest way through an expert made of others would cost, and `overhead`: a price for `add`.
        def dearest(catalog: CatalogState&, made: Learned, overhead: f64) -> f64 error[LearnedError] can[Memory.Allocate, Abort.Panic]:
            cost: f64 =
                experts: darray[ExpertNumber] = parts(made)
                try known(catalog, experts[:])
                match made:
                    Learned.Corrected(incumbent, feature, labels): cost_of(catalog, feature) + cost_of(catalog, incumbent)
                    Learned.Regional(incumbent, feature, regions):
                        cost_of(catalog, feature) + (max(most, cost_of(catalog, region.target)) for region in regions with most: f64 = cost_of(catalog, incumbent))
                    Learned.Tree(features, nodes):
                        try checked_nodes(nodes[:], features.count)
                        costs: darray[f64] = [cost_of(catalog, feature) for feature in features]
                        tree_cost(costs[:], nodes[:])
                    _: (total + cost_of(catalog, expert) for expert in experts with total: f64 = 0.0)
            overhead + cost
