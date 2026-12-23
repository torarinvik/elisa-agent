"""
Learns experts from what others say of cases whose labels are known (THEORY §36.4, §36.6, §36.14). A learner gives what was
learned as values and adds nothing to a catalog. It learns from the cases that it is given and judges nothing.
"""
include "./types.elisa.inc"
include "../discovery/trees.elisa.inc"
include "../intervals/fitting.elisa.inc"

error LearningError:
    # There are no cases, a label or an answer is missing, or a limit is nought.
    Cases
    # A measured number, or a cost, is not finite, or a cost is below nought.
    Numbers
    # The host has no key for a code.
    Codes
    # Splits are looked ahead further than can be gone through.
    Deep

# An expert that tells cases apart, and the head that gives the label for what it says: add the first as `Learned.Measured`, and
# then the head on it.
struct LearnedCode:
    code: LearnedWork
    head: LearnedWork

# What features say of cases: that of feature `f` for case `c` stands at `f * labels.len + c`.
struct FeatureAnswers:
    features: view[ExpertNumber]
    costs: view[f64]
    said: view[ValueKey]
    labels: view[ValueKey]

module LearnedFitting:
    private:
        # Equal keys as equal numbers from nought on, in the order in which they come first.
        def numbered(keys: view[ValueKey]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for key in keys |numbers: darray[i64] = [], known: NumberMap = NumberMaps::empty()| -> numbers:
                number: i64 = NumberMaps::found(&known, key.number.i64(), known.used.i64())
                NumberMaps::put(&known, key.number.i64(), number)
                numbers.push(number)

        # How often each number comes, for numbers below that of all.
        def tallied(numbers: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for number in numbers |counts: darray[i64] = [0 for _ in numbers]| -> counts:
                counts[number] <- counts[number] + 1

        # The first place of the number that comes most often, of those as often the one that comes first.
        def most_common(numbers: view[i64]) -> usize can[Memory.Allocate, Abort.Panic]:
            counts: darray[i64] = tallied(numbers)
            for place, number in numbers.enumerate() |best: usize = 0| -> best:
                best <- place if counts[number] > counts[numbers[best]] else best

        # The places of each number among `numbers`, in their order.
        def grouped(numbers: view[i64]) -> ChainTable can[Memory.Allocate, Abort.Panic]:
            for place, number in numbers.enumerate() |groups: ChainTable = Chains::empty()| -> groups:
                Chains::add(&groups, number, place.i64())

        # The commonest label of these cases, of those as common the one that comes first among them.
        def commonest(groups: ChainTable&, group: i64, labels: view[i64], counts: mutable view[i64]) -> usize can[Abort.Panic]:
            while cell >= 0 |cell: i64 = Chains::start(groups, group), counts|:
                counts[labels[groups.items[cell]]] <- counts[labels[groups.items[cell]]] + 1
                cell <- groups.next[cell]
            best: i64 =
                while cell >= 0 |best: i64 = groups.items[Chains::start(groups, group)], cell: i64 = Chains::start(groups, group)| -> best:
                    best <- groups.items[cell] if counts[labels[groups.items[cell]]] > counts[labels[best]] else best
                    cell <- groups.next[cell]
            while cell >= 0 |cell: i64 = Chains::start(groups, group), counts|:
                counts[labels[groups.items[cell]]] <- 0
                cell <- groups.next[cell]
            best.usize()

        def code_key(code: usize) -> ValueKey error[LearningError] can[LearnedHost]:
            value: ValueNumber = get LearnedHost.code(code) else raise LearningError.Codes
            get LearnedHost.key(value) else raise LearningError.Codes

        def told(reason: IntervalError) -> LearningError:
            LearningError.Numbers if reason == IntervalError.Unmeasured else LearningError.Cases

        def told_of_tree(reason: TreeError) -> LearningError:
            match reason:
                TreeError.Deep: LearningError.Deep
                TreeError.Malformed: LearningError.Numbers
                TreeError.Stopped: LearningError.Numbers

        # Only equal numbers are compared, and nobody is asked for a cut or a boundary.
        handler static NobodyMeasures() for IntervalCaller:
            def measure(row: i64, measured: mutable f64&) -> i64:
                -1
            def rank(below: view[i64], above: view[i64], order: view[i64], liked: mutable f64&) -> i64:
                -1
            def place(lower: f64, upper: f64, boundary: mutable f64&) -> i64:
                -1

        # The columns of features as numbers.
        handler static GivenAnswers(numbers: view[i64], costs: view[f64], cases: i64) for FeatureCaller:
            def value(feature: i64, case: i64) -> i64:
                numbers[feature * cases + case]
            def propose(cases: view[i64]) -> i64:
                -1
            def cost(feature: i64) -> f64:
                costs[feature]

        # Writes the cuts and for each interval a case with its commonest label, and gives how many intervals there are.
        def cut(measured: view[f64], classes: view[i64], placing: BoundaryPlacing, boundaries: mutable view[f64], rows: mutable view[i64]) -> usize error[LearningError] can[Memory.Allocate, Abort.Panic]:
            labels: i64 = (max(high, class) for class in classes with high: i64 = 0) + 1
            can IntervalCaller with NobodyMeasures():
                catch Intervals::refined(measured, classes, labels, FittingWay{ranking: CutRanking.Lowest, placing: placing}, boundaries, rows):
                    count: return count.usize()
                    error reason: raise told(reason)

        def node(tree: FeatureTree&, answers: FeatureAnswers, place: view[usize], number: i64) -> DecisionNode can[Memory.Allocate, Abort.Panic]:
            entry: TreeNode = tree.nodes[number]
            answer: NodeAnswer = NodeAnswer.Label(answers.labels[entry.label])
            if entry.feature < 0:
                DecisionNode.Gives(answer)
            else:
                children: darray[Keyed[usize]] =
                    first: i64 = entry.feature * answers.labels.len.i64()
                    [Keyed[usize]{key: answers.said[first + tree.nodes[child].case], target: child.usize()} for child in entry.children..<entry.children + entry.count]
                DecisionNode.Asks(place[entry.feature], answer, children)

        # The tree as a value, with only the features that it asks.
        def tree_value(tree: FeatureTree&, answers: FeatureAnswers) -> Learned can[Memory.Allocate, Abort.Panic]:
            nodes: darray[DecisionNode] =
                places: darray[usize] =
                    for feature in FeatureTrees::features_used(tree) |places: darray[usize] = [0 for _ in answers.features], used: usize = 0| -> places:
                        places[feature] <- used
                        used <- used + 1
                [node(tree, answers, places[:], number) for number in 0..<tree.nodes.count.i64()]
            Learned.Tree([answers.features[feature] for feature in FeatureTrees::features_used(tree)], nodes)

    public:
        # The commonest label for each thing that a feature says, and for all else the commonest of all. Of labels that are as
        # common the one that comes first stands.
        def table(said: view[ValueKey], labels: view[ValueKey]) -> LearnedWork error[LearningError] can[Memory.Allocate, Abort.Panic]:
            raise LearningError.Cases if said.len == 0 or said.len != labels.len
            numbers: darray[i64] = numbered(said)
            classes: darray[i64] = numbered(labels)
            groups: ChainTable = grouped(numbers[:])
            entries: darray[Keyed[ValueKey]] =
                for case, number in numbers.enumerate() |entries: darray[Keyed[ValueKey]] = [], counts: mutable darray[i64] = [0 for _ in labels]| -> entries:
                    if number == entries.count.i64():
                        entries.push(Keyed[ValueKey]{key: said[case], target: labels[commonest(&groups, number, classes[:], counts[:])]})
            LearnedWork.Table(entries, labels[most_common(classes[:])])

        # Cuts measured numbers into at most `most` intervals, one cut after another where it gives the most cases their label,
        # and gives each interval its commonest label.
        def intervals(measured: view[f64], labels: view[ValueKey], most: usize, placing: BoundaryPlacing = BoundaryPlacing.Upper) -> LearnedCode error[LearningError] can[LearnedHost, Memory.Allocate, Abort.Panic]:
            raise LearningError.Cases if measured.len == 0 or measured.len != labels.len or most == 0
            boundaries: mutable darray[f64] = [0.0 for _ in 0..<min(most, measured.len)]
            rows: mutable darray[i64] = [0 for _ in boundaries]
            classes: darray[i64] = numbered(labels)
            count: usize = try cut(measured, classes[:], placing, boundaries[:], rows[:])
            entries: darray[Keyed[ValueKey]] =
                for interval in 0..<count |entries: darray[Keyed[ValueKey]] = []| -> entries:
                    entries.push(Keyed[ValueKey]{key: (try code_key(interval)), target: labels[rows[interval]]})
            LearnedCode{code: LearnedWork.Cuts(boundaries[0:count - 1].clone()), head: LearnedWork.Table(entries, labels[rows[0]])}

        # Grows a tree that asks one feature after another. `limits.proposing` is for callers that have features made.
        def tree(answers: FeatureAnswers, limits: TreeLimits&) -> Learned error[LearningError] can[Memory.Allocate, Abort.Panic]:
            cases: usize = answers.labels.len
            raise LearningError.Cases if cases == 0 or answers.said.len != answers.features.len * cases or answers.costs.len != answers.features.len or limits.proposing
            columns: darray[i64] = [number for feature in 0..<answers.features.len for number in numbered(answers.said[feature * cases:(feature + 1) * cases])]
            classes: darray[i64] = numbered(answers.labels)
            can FeatureCaller with GivenAnswers(columns[:], answers.costs, cases.i64()):
                catch FeatureTrees::grown(classes[:], answers.features.len.i64(), limits):
                    grown: return tree_value(&grown, answers)
                    error reason: raise told_of_tree(reason)
