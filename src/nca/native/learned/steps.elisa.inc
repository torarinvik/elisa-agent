"""
Learned experts written as the steps of a composite (THEORY §36). An operand is an input of the case by its place, or the
result of a step by the arity and the place of that step.
"""
include "../public/learned/values.elisa"

# A node of a tree, whose operation `label` gives its answer.
enum TreeSteps:
    # Asks a feature by its place among the tree's. `choice` tells which child to go on with, from one on, or nought for none.
    Asks(feature: usize, choice: OperationNumber, label: OperationNumber, children: darray[usize])
    Gives(label: OperationNumber)

struct WrittenSteps:
    steps: mutable darray[Step]
    operands: mutable darray[i64]
    targets: mutable darray[i64]

module LearnedSteps:
    private:
        def begun(arity: i64) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            WrittenSteps{steps: [], operands: [place for place in 0..<arity], targets: []}

        # Asks an expert about the inputs of the case, and gives the operand of its answer.
        def ask(written: mutable WrittenSteps&, arity: i64, expert: ExpertNumber) -> i64 can[Memory.Allocate]:
            written.steps.push(Step.Call(expert, 0, arity))
            arity + written.steps.count.i64() - 1

        # Where these operands stand in a row.
        def lent(written: mutable WrittenSteps&, operands: view[i64]) -> i64 can[Memory.Allocate]:
            first: i64 = written.operands.count.i64()
            written.operands.extend(operands)
            first

        def give(written: mutable WrittenSteps&, operand: i64) -> void can[Memory.Allocate]:
            written.steps.push(Step.Give(operand))

        # Asks an expert about the case and ends with what it says.
        def give_expert(written: mutable WrittenSteps&, arity: i64, expert: ExpertNumber) -> void can[Memory.Allocate]:
            give(written, ask(written, arity, expert))

        # Ends with what an operation makes of some operands.
        def give_work(written: mutable WrittenSteps&, arity: i64, operation: OperationNumber, operands: view[i64]) -> void can[Memory.Allocate]:
            written.steps.push(Step.Own(operation, lent(written, operands), operands.len.i64()))
            give(written, arity + written.steps.count.i64() - 1)

        # Goes on at one of so many steps, which `targets` receives once they are written. Gives where they stand in it.
        def branch(written: mutable WrittenSteps&, operation: OperationNumber, operand: i64, many: i64) -> usize can[Memory.Allocate, Abort.Panic]:
            ways: usize = written.targets.count
            for _ in 0..<many |written|:
                written.targets.push(-1)
            _ = |written|
                operands: i64[1] = [operand]
                written.steps.push(Step.Branch(operation, lent(written, operands[:]), 1, ways.i64(), many))
            ways

        # Lets a way lead to the step that is written next.
        def lead(written: mutable WrittenSteps&, way: usize) -> void can[Abort.Panic]:
            written.targets[way] <- written.steps.count.i64()

        # What an expert says of the case, at the end of a way.
        def end_with_expert(written: mutable WrittenSteps&, arity: i64, way: usize, expert: ExpertNumber) -> void can[Memory.Allocate, Abort.Panic]:
            lead(written, way)
            give_expert(written, arity, expert)

        def give_label(written: mutable WrittenSteps&, arity: i64, label: OperationNumber) -> void can[Memory.Allocate]:
            nothing: i64[1] = [0]
            give_work(written, arity, label, nothing[0:0])

        # What an operation gives without any operand, at the end of a way.
        def end_with_label(written: mutable WrittenSteps&, arity: i64, way: usize, label: OperationNumber) -> void can[Memory.Allocate, Abort.Panic]:
            lead(written, way)
            give_label(written, arity, label)

        # Writes what a node of a tree does, and enters where in the targets the way to each of its children stands.
        def write_node(written: mutable WrittenSteps&, entries: mutable darray[usize?]&, arity: i64, features: view[ExpertNumber], node: TreeSteps) -> void can[Memory.Allocate, Abort.Panic]:
            match node:
                TreeSteps.Asks(feature, choice, label, children):
                    ways: usize = branch(written, choice, ask(written, arity, features[feature]), children.count.i64() + 1)
                    end_with_label(written, arity, ways, label)
                    for place, child in children.enumerate() |entries|:
                        entries[child] <- ways + place + 1
                TreeSteps.Gives(label):
                    give_label(written, arity, label)

        def asks_known(node: TreeSteps, features: usize) -> bool:
            match node:
                TreeSteps.Asks(feature, choice, label, children): feature < features
                TreeSteps.Gives(label): true

    public:
        def decoded(arity: i64, feature: ExpertNumber, head: ExpertNumber) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            written: mutable WrittenSteps = begun(arity)
            _ = |written|
                _ = |written|
                    said: i64[1] = [ask(&written, arity, feature)]
                    written.steps.push(Step.Call(head, lent(&written, said[:]), 1))
                give(&written, arity + 1)
            written

        def combined(arity: i64, head: ExpertNumber, features: view[ExpertNumber]) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            written: mutable WrittenSteps = begun(arity)
            _ = |written|
                _ = |written|
                    said: darray[i64] =
                        for feature in features |said: darray[i64] = [], written| -> said:
                            said.push(ask(&written, arity, feature))
                    written.steps.push(Step.Call(head, lent(&written, said[:]), features.len.i64()))
                give(&written, arity + features.len.i64())
            written

        def measured(arity: i64, measurement: ExpertNumber, work: OperationNumber) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            written: mutable WrittenSteps = begun(arity)
            _ = |written|
                said: i64[1] = [ask(&written, arity, measurement)]
                give_work(&written, arity, work, said[:])
            written

        # Work on the first input.
        def applied(work: OperationNumber) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            written: mutable WrittenSteps = begun(1)
            _ = |written|
                input: i64[1] = [0]
                give_work(&written, 1, work, input[:])
            written

        def joint(arity: i64, left: ExpertNumber, right: ExpertNumber, pair: OperationNumber) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            written: mutable WrittenSteps = begun(arity)
            _ = |written|
                both: i64[2] = [ask(&written, arity, left), ask(&written, arity, right)]
                give_work(&written, arity, pair, both[:])
            written

        # `known` tells whether what the feature says has a label: nought for none, or one, and then `label` gives it.
        def corrected(arity: i64, incumbent: ExpertNumber, feature: ExpertNumber, known: OperationNumber, label: OperationNumber) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            written: mutable WrittenSteps = begun(arity)
            _ = |written|
                said: i64[1] = [ask(&written, arity, feature)]
                _ = |written|
                    ways: usize = branch(&written, known, said[0], 2)
                    end_with_expert(&written, arity, ways, incumbent)
                    lead(&written, ways + 1)
                give_work(&written, arity, label, said[:])
            written

        # `region` tells the place of the specialist, from one on, or nought for the incumbent.
        def regional(arity: i64, incumbent: ExpertNumber, feature: ExpertNumber, specialists: view[ExpertNumber], region: OperationNumber) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            written: mutable WrittenSteps = begun(arity)
            _ = |written|
                ways: usize = branch(&written, region, ask(&written, arity, feature), specialists.len.i64() + 1)
                end_with_expert(&written, arity, ways, incumbent)
                for place, specialist in specialists.enumerate() |written|:
                    end_with_expert(&written, arity, ways + place + 1, specialist)
            written

        # Every node but the first is the child of one before it, and of that one alone.
        def tree(arity: i64, features: view[ExpertNumber], nodes: view[TreeSteps]) -> WrittenSteps can[Memory.Allocate, Abort.Panic]:
            requires all node in nodes where asks_known(node, features.len)
            for place, node in nodes.enumerate() |written: WrittenSteps = begun(arity), entries: darray[usize?] = [null for _ in nodes]| -> written:
                if entries[place] is way:
                    lead(&written, way)
                write_node(&written, &entries, arity, features, node)
