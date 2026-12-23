"""
Growing a tree of features from labelled cases (THEORY §36.6, §36.7, §36.15).

Nodes are split in the order in which they come. A split is judged by how many cases the commonest label of each part is
right on, then by what its features cost, then by the order of the features. It is judged after as many further splits as
are looked ahead, each the best for its part; what a part comes to is kept, and only so many are worked out. A feature is
used once on each way through the tree. A node may have features proposed for its cases, which stay below it.
"""
include "./features.elisa.inc"

struct TreeLimits:
    # The most nodes, leaves included, and how many splits follow on each other in judging one.
    nodes: i64
    ahead: i64
    # The most parts that are worked out in looking ahead.
    parts: i64
    # Whether features are proposed for each node that is to be split.
    proposing: bool

struct TreeNode:
    # The feature that splits it or -1, and its children, which are numbered on.
    feature: mutable i64
    children: mutable i64
    count: mutable i64
    parent: i64
    # The first of its cases, and the first of these with the label that most have.
    case: i64
    label: i64
    # The row of the features it may use.
    offer: mutable i64

# Groups of cases lie on a pile, the groups of a group above it.
struct TreePile:
    cases: mutable darray[i64]
    ends: mutable darray[i64]
    efforts: mutable darray[f64]
    words: mutable darray[i64]
    # For each value its group or -1, for each label how many have it, and for each feature whether it is in use.
    groups: mutable darray[i64]
    tallies: mutable darray[i64]
    used: mutable darray[bool]

# What the parts looked at come to, by the splits left, the features and the cases.
struct Projections:
    known: mutable WordTable
    scores: mutable darray[i64]
    efforts: mutable darray[f64]
    # How many parts were worked out, and whether more were wanted.
    parts: mutable i64
    exhausted: mutable bool

struct FeatureTree:
    memory: owned region
    labels: darray[i64] @memory
    columns: mutable FeatureColumns @memory
    nodes: mutable darray[TreeNode] @memory
    # The cases of each node, and rows of features.
    members: mutable NumberRows @memory
    offers: mutable NumberRows @memory
    # The child of a node for a value.
    entries: mutable NumberMap @memory
    pile: mutable TreePile @memory
    projections: mutable Projections @memory

# How much was on the pile.
struct PileMarks:
    cases: usize
    ends: usize
    efforts: usize

# How many cases are answered rightly, and what the features asked for that cost.
struct SplitWorth:
    right: i64
    effort: f64

module FeatureTrees:
    private:
        const MostDeep: i64 = 1000

        def cell(tree: FeatureTree&, feature: i64, case: i64) -> i64 can[Abort.Panic]:
            Columns::cell(&tree.columns, feature, Rows::row(&tree.members, tree.columns.nodes[feature]), case)

        def better(worth: SplitWorth, best: SplitWorth) -> bool:
            worth.right > best.right or (worth.right == best.right and worth.effort < best.effort)

        # Counts the labels of the cases on the pile from `start`, and gives how many have the commonest.
        def tally(tree: mutable FeatureTree&, start: usize, end: usize) -> i64 can[Abort.Panic]:
            for at in start..<end |tree, most: i64 = 0| -> most:
                label: i64 = tree.labels[tree.pile.cases[at]]
                tree.pile.tallies[label] <- tree.pile.tallies[label] + 1
                most <- tree.pile.tallies[label] if tree.pile.tallies[label] > most else most

        def forget_tally(tree: mutable FeatureTree&, start: usize, end: usize) -> void can[Abort.Panic]:
            for at in start..<end |tree|:
                tree.pile.tallies[tree.labels[tree.pile.cases[at]]] <- 0

        # The first case with the label that most have.
        def commonest(tree: mutable FeatureTree&, start: usize, end: usize) -> i64 can[Abort.Panic]:
            found: i64 = |tree|
                most: i64 = tally(tree, start, end)
                for at in start..<end |found: i64 = -1| -> found:
                    if tree.pile.tallies[tree.labels[tree.pile.cases[at]]] == most:
                        found <- tree.pile.cases[at]
                        break
            forget_tally(tree, start, end)
            found

        # Counts the groups that a feature makes of cases on the pile, whose sizes go to `ends`.
        def count_groups(tree: mutable FeatureTree&, feature: i64, start: usize, end: usize) -> void can[Memory.Allocate, Abort.Panic]:
            for at in start..<end |tree, first: usize = tree.pile.ends.count|:
                value: i64 = cell(tree, feature, tree.pile.cases[at])
                if tree.pile.groups[value] < 0:
                    tree.pile.groups[value] <- tree.pile.ends.count.i64()
                    tree.pile.ends.push(0)
                tree.pile.ends[tree.pile.groups[value]] <- tree.pile.ends[tree.pile.groups[value]] + 1

        # Lays the groups out on top of the pile in the order in which they come first. Says
        # whether there are any from `first` on.
        def lay_groups(tree: mutable FeatureTree&, feature: i64, start: usize, end: usize, first: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if first == tree.pile.ends.count
            for group in first..<tree.pile.ends.count |tree, next: i64 = tree.pile.cases.count.i64()|:
                size: i64 = tree.pile.ends[group]
                tree.pile.ends[group] <- next
                next <- next + size
            for _ in start..<end |tree|:
                tree.pile.cases.push(0)
            for at in start..<end |tree|:
                group: i64 = tree.pile.groups[cell(tree, feature, tree.pile.cases[at])]
                tree.pile.cases[tree.pile.ends[group]] <- tree.pile.cases[at]
                tree.pile.ends[group] <- tree.pile.ends[group] + 1
            true

        # Splits the cases on the pile from `start` by a feature. The groups go on top of it where there are more than one
        # and no more than `most`; says whether they do.
        def split(tree: mutable FeatureTree&, feature: i64, start: usize, end: usize, most: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            laid: bool = |tree|
                first: usize = tree.pile.ends.count
                count_groups(tree, feature, start, end)
                if tree.pile.ends.count < first + 2 or (tree.pile.ends.count - first).i64() > most:
                    tree.pile.ends.resize(first)
                lay_groups(tree, feature, start, end, first)
            for at in start..<end |tree|:
                tree.pile.groups[cell(tree, feature, tree.pile.cases[at])] <- -1
            laid

        def unwound(tree: mutable FeatureTree&, marks: PileMarks, worth: SplitWorth) -> SplitWorth can[Memory.Allocate, Abort.Panic]:
            tree.pile.cases.resize(marks.cases)
            tree.pile.ends.resize(marks.ends)
            tree.pile.efforts.resize(marks.efforts)
            worth

        # What the groups on the pile above these marks come to, and what was paid to tell them apart.
        def groups_worth(tree: mutable FeatureTree&, marks: PileMarks, paid: f64, offer: i64, ahead: i64, limits: TreeLimits&, level: i64) -> SplitWorth error[TreeError] can[Memory.Allocate, Abort.Panic]:
            right: i64 =
                for group in marks.ends..<tree.pile.ends.count |tree, right: i64 = 0| -> right:
                    worth: SplitWorth = try projected(tree, offer, (tree.pile.ends[group - 1].usize() if group > marks.ends else marks.cases), tree.pile.ends[group].usize(), ahead, limits, level)
                    tree.pile.efforts.push(worth.effort)
                    right <- right + worth.right
            SplitWorth{right: right, effort: paid + Sums::compensated(tree.pile.efforts[marks.efforts:])}

        # What a split by a feature comes to, or -1 right where it makes one group only or more than `most`.
        def judged(tree: mutable FeatureTree&, feature: i64, offer: i64, start: usize, end: usize, ahead: i64, most: i64, limits: TreeLimits&, level: i64) -> SplitWorth error[TreeError] can[Memory.Allocate, Abort.Panic]:
            marks: PileMarks = PileMarks{cases: tree.pile.cases.count, ends: tree.pile.ends.count, efforts: tree.pile.efforts.count}
            return SplitWorth{right: -1, effort: 0.0} if not split(tree, feature, start, end, most)
            tree.pile.used[feature] <- true
            worth: SplitWorth = try groups_worth(tree, marks, tree.columns.costs[feature] * (end - start).f64(), offer, ahead, limits, level + 1)
            tree.pile.used[feature] <- false
            unwound(tree, marks, worth)

        # Writes what tells a part from others: the splits left, the features not in use and the cases. Says whether there is
        # such a feature.
        def name_part(tree: mutable FeatureTree&, offer: i64, start: usize, end: usize, ahead: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            tree.pile.words.resize(0)
            tree.pile.words.push(ahead)
            for at in Rows::start(&tree.offers, offer)..<tree.offers.ends[offer] |tree|:
                tree.pile.words.push(tree.offers.values[at]) if not tree.pile.used[tree.offers.values[at]]
            tree.pile.words.push(-1)
            open: bool = tree.pile.words.count > 2
            for at in start..<end |tree|:
                tree.pile.words.push(tree.pile.cases[at])
            open

        # What a part comes to after the best splits that follow.
        def projected(tree: mutable FeatureTree&, offer: i64, start: usize, end: usize, ahead: i64, limits: TreeLimits&, level: i64) -> SplitWorth error[TreeError] can[Memory.Allocate, Abort.Panic]:
            unsplit: SplitWorth = |tree|
                most: i64 = tally(tree, start, end)
                forget_tally(tree, start, end)
                SplitWorth{right: most, effort: 0.0}
            return unsplit if ahead == 0 or unsplit.right == (end - start).i64() or not name_part(tree, offer, start, end, ahead)
            _ =
                known: i64 = WordTables::find(&tree.projections.known, tree.pile.words[:])
                return SplitWorth{right: tree.projections.scores[known], effort: tree.projections.efforts[known]} if known >= 0
            if tree.projections.parts >= limits.parts:
                tree.projections.exhausted <- true
                return unsplit
            raise TreeError.Deep if level > MostDeep
            try worked_out(tree, offer, start, end, ahead, limits, level, unsplit)

        # Works out what a part comes to, and keeps it.
        def worked_out(tree: mutable FeatureTree&, offer: i64, start: usize, end: usize, ahead: i64, limits: TreeLimits&, level: i64, unsplit: SplitWorth) -> SplitWorth error[TreeError] can[Memory.Allocate, Abort.Panic]:
            tree.projections.parts <- tree.projections.parts + 1
            best: SplitWorth = try best_split(tree, offer, start, end, ahead - 1, limits, level, unsplit)
            _ = name_part(tree, offer, start, end, ahead)
            WordTables::append(&tree.projections.known, tree.pile.words[:])
            tree.projections.scores.push(best.right)
            tree.projections.efforts.push(best.effort)
            best

        def best_split(tree: mutable FeatureTree&, offer: i64, start: usize, end: usize, ahead: i64, limits: TreeLimits&, level: i64, unsplit: SplitWorth) -> SplitWorth error[TreeError] can[Memory.Allocate, Abort.Panic]:
            for at in Rows::start(&tree.offers, offer)..<tree.offers.ends[offer] |tree, best: SplitWorth = unsplit| -> best:
                continue if tree.pile.used[tree.offers.values[at]]
                worth: SplitWorth = try judged(tree, tree.offers.values[at], offer, start, end, ahead, (end - start).i64(), limits, level)
                best <- worth if better(worth, best) else best

        # The feature that a node is best split by into no more than `most` groups, the first of equals, or -1.
        def chosen(tree: mutable FeatureTree&, offer: i64, most: i64, limits: TreeLimits&) -> i64 error[TreeError] can[Memory.Allocate, Abort.Panic]:
            for at in Rows::start(&tree.offers, offer)..<tree.offers.ends[offer] |tree, chosen: i64 = -1, best: SplitWorth = SplitWorth{right: -1, effort: 0.0}| -> chosen:
                feature: i64 = tree.offers.values[at]
                worth: SplitWorth = try judged(tree, feature, offer, 0, tree.pile.cases.count, limits.ahead - 1, most, limits, 0)
                if worth.right >= 0 and better(worth, best):
                    best <- worth
                    chosen <- feature

        # Adds a row with the features of another but one, and those from `first` on. Gives its number.
        def add_offer(tree: mutable FeatureTree&, offer: i64, but: i64, first: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            for at in (Rows::start(&tree.offers, offer) if offer >= 0 else 0)..<(tree.offers.ends[offer] if offer >= 0 else 0) |tree|:
                tree.offers.values.push(tree.offers.values[at]) if tree.offers.values[at] != but
            for feature in first..<Columns::count(&tree.columns) |tree|:
                tree.offers.values.push(feature)
            tree.offers.ends.push(tree.offers.values.count.i64())
            tree.offers.ends.count.i64() - 1

        # Puts the cases of a node on the pile, which is empty.
        def take_up(tree: mutable FeatureTree&, node: i64) -> void can[Memory.Allocate, Abort.Panic]:
            for at in Rows::start(&tree.members, node)..<tree.members.ends[node] |tree|:
                tree.pile.cases.push(tree.members.values[at])

        # Asks the features from `first` below `count` about the cases of a node.
        def ask_features(tree: mutable FeatureTree&, node: i64, count: i64) -> void error[TreeError] can[FeatureCaller, Memory.Allocate, Abort.Panic]:
            raise TreeError.Stopped if count < 0
            raise TreeError.Malformed if count < Columns::count(&tree.columns)
            while Columns::count(&tree.columns) < count |tree|:
                try Columns::ask(&tree.columns, node, Rows::row(&tree.members, node), tree.labels.count.i64())
                tree.pile.used.push(false)

        def propose_features(tree: mutable FeatureTree&, node: i64) -> void error[TreeError] can[FeatureCaller, Memory.Allocate, Abort.Panic]:
            before: i64 = Columns::count(&tree.columns)
            try ask_features(tree, node, FeatureCaller.propose(Rows::row(&tree.members, node)))
            tree.nodes[node].offer <- add_offer(tree, tree.nodes[node].offer, -1, before)

        def add_node(tree: mutable FeatureTree&, parent: i64, offer: i64, start: usize, end: usize) -> void can[Memory.Allocate, Abort.Panic]:
            label: i64 = commonest(tree, start, end)
            tree.nodes.push(TreeNode{feature: -1, children: 0, count: 0, parent: parent, case: tree.pile.cases[start], label: label, offer: offer})

        def add_child(tree: mutable FeatureTree&, node: i64, feature: i64, offer: i64, start: usize, end: usize) -> void can[Memory.Allocate, Abort.Panic]:
            NumberMaps::put(&tree.entries, node * tree.labels.count.i64() + cell(tree, feature, tree.pile.cases[start]), tree.nodes.count.i64())
            Rows::add(&tree.members, tree.pile.cases[start:end])
            add_node(tree, node, offer, start, end)

        # Gives a node its children: a group of its cases for each thing that a feature says of them.
        def divide(tree: mutable FeatureTree&, node: i64, feature: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            _ = split(tree, feature, 0, tree.pile.cases.count, tree.pile.cases.count.i64())
            tree.nodes[node].feature <- feature
            tree.nodes[node].children <- tree.nodes.count.i64()
            tree.nodes[node].count <- tree.pile.ends.count.i64()
            _ = |tree|
                above: usize = Rows::size(&tree.members, node).usize()
                offer: i64 = add_offer(tree, tree.nodes[node].offer, feature, Columns::count(&tree.columns))
                for group in 0..<tree.pile.ends.count |tree|:
                    add_child(tree, node, feature, offer, (tree.pile.ends[group - 1].usize() if group > 0 else above), tree.pile.ends[group].usize())
            tree.nodes[node].count

        # Splits a node if it can be, and says into how many.
        def settle(tree: mutable FeatureTree&, node: i64, most: i64, limits: TreeLimits&) -> i64 error[TreeError] can[FeatureCaller, Memory.Allocate, Abort.Panic]:
            tree.pile.cases.resize(0)
            tree.pile.ends.resize(0)
            take_up(tree, node)
            _ = |tree|
                alike: bool = tally(tree, 0, tree.pile.cases.count) == tree.pile.cases.count.i64()
                forget_tally(tree, 0, tree.pile.cases.count)
                return 0 if alike or most < 2
            if limits.proposing:
                try propose_features(tree, node)
            feature: i64 = try chosen(tree, tree.nodes[node].offer, most, limits)
            return 0 if feature < 0
            divide(tree, node, feature)

        # A tree to be grown from all cases.
        def planted(labels: view[i64]) -> FeatureTree can[Memory.Allocate, Abort.Panic]:
            region memory(65536)
            FeatureTree{
                memory: move memory, labels: labels.clone(), columns: Columns::empty(), nodes: [],
                members: NumberRows{values: [case.i64() for case in 0..<labels.len], ends: [labels.len.i64()]},
                offers: Rows::empty(), entries: NumberMaps::empty(),
                pile: TreePile{cases: [case.i64() for case in 0..<labels.len], ends: [], efforts: [], words: [], groups: [-1 for _ in labels], tallies: [0 for _ in labels], used: []},
                projections: Projections{known: WordTables::empty(), scores: [], efforts: [], parts: 0, exhausted: false}
            }

        def grow(tree: mutable FeatureTree&, features: i64, limits: TreeLimits&) -> void error[TreeError] can[FeatureCaller, Memory.Allocate, Abort.Panic]:
            add_node(tree, -1, 0, 0, tree.labels.count)
            try ask_features(tree, 0, features)
            _ = add_offer(tree, -1, -1, 0)
            for node in 0..<limits.nodes |tree, left: i64 = limits.nodes - 1|:
                break if node >= tree.nodes.count.i64()
                left <- left - (try settle(tree, node, left, limits))

    public:
        # Grows a tree over cases with these labels, numbers from 0 below that of the cases. There are `features` at first.
        def grown(labels: view[i64], features: i64, limits: TreeLimits&) -> FeatureTree error[TreeError] can[FeatureCaller, Memory.Allocate, Abort.Panic]:
            raise TreeError.Malformed if labels.len == 0 or features < 0 or labels.len > 1 << 31 or limits.nodes < 1 or limits.ahead < 1 or limits.parts < 0
            raise TreeError.Malformed if any label in labels where label < 0 or label >= labels.len.i64()
            tree: mutable FeatureTree = planted(labels)
            _ = |tree|
                try grow(&tree, features, limits)
            move tree

        # The labels of a node's cases in the order in which they come first, two numbers each: the first case and how many.
        def counts(tree: FeatureTree&, node: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires node >= 0 and node < tree.nodes.count.i64()
            for case in Rows::row(&tree.members, node) |pairs: darray[i64] = [], places: NumberMap = NumberMaps::empty()| -> pairs:
                place: i64 = NumberMaps::found(&places, tree.labels[case], -1)
                if place >= 0:
                    pairs[place + 1] <- pairs[place + 1] + 1
                else:
                    NumberMaps::put(&places, tree.labels[case], pairs.count.i64())
                    pairs.push(case)
                    pairs.push(1)

        # Where, in the column of the feature that splits its parent, stands what brings a case to a node.
        def key_place(tree: FeatureTree&, node: i64) -> i64 can[Abort.Panic]:
            requires node > 0 and node < tree.nodes.count.i64()
            feature: i64 = tree.nodes[tree.nodes[node].parent].feature
            Columns::place(&tree.columns, feature, Rows::row(&tree.members, tree.columns.nodes[feature]), tree.nodes[node].case)

        # The node that a new case comes to, by asking features about case 0. A value never met before may be any number from
        # that of all cases on.
        def followed(tree: FeatureTree&) -> i64 error[TreeError] can[FeatureCaller, Abort.Panic]:
            while tree.nodes[node].feature >= 0 |node: i64 = 0| -> node:
                next: i64 =
                    value: i64 = FeatureCaller.value(tree.nodes[node].feature, 0)
                    raise TreeError.Stopped if value < 0
                    NumberMaps::found(&tree.entries, node * tree.labels.count.i64() + value, -1) if value < tree.labels.count.i64() else -1
                break if next < 0
                node <- next

        # The features that split a node, each once, in their order.
        def features_used(tree: FeatureTree&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            used: darray[bool] =
                for node in tree.nodes |used: darray[bool] = [false for _ in 0..<Columns::count(&tree.columns)]| -> used:
                    continue if node.feature < 0
                    used[node.feature] <- true
            [feature.i64() for feature in 0..<used.count if used[feature]]

        # What asking every feature that is used costs.
        def cost(tree: FeatureTree&) -> f64 can[Memory.Allocate, Abort.Panic]:
            costs: darray[f64] = [tree.columns.costs[feature] for feature in features_used(tree)]
            Sums::compensated(costs[:])
