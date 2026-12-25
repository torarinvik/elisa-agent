"""Plans that branch on what is seen, made from a Python caller's classes and written into its containers."""
include "./python_branches.elisa.inc"

module Foresight:
    private:
        # Calls the caller's class with an action, a worth and the plans after each outcome.
        def branch(asked: BranchObjects, make: py::Object, act: i64, worth: f64, after: py::Object) -> py::Object error[NumberingError]:
            number: py::Object = get PyFloat_FromDouble(worth) else raise NumberingError.Raised
            defer block:
                Py_DecRef(number)
            arguments: py::Object[3] = [asked.nothing if act < 0 else try BranchLabels::action(asked, act), number, after]
            get PyObject_Vectorcall(make, &arguments[0], 3, null) else raise NumberingError.Raised

        # A plan with those after it, which stand in the list of plans.
        def made(branches: Branches&, asked: BranchObjects, make: py::Object, plans: py::Object, places: NumberMap&, node: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            after: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(after)
            _ =
                shown = BranchPlans::shown_after(branches, node)
                for edge in shown.first..<shown.end:
                    plan: py::Object = get PyList_GetItem(plans, NumberMaps::found(places, branches.edges.children[edge], -1).isize()) else raise NumberingError.Raised
                    raise NumberingError.Raised if PyDict_SetItem(after, (try BranchLabels::outcome(asked, branches.edges.outcomes[edge])), plan) != 0
            try branch(asked, make, branches.nodes.best[node], branches.nodes.worths[node], after)

        # The nodes of a plan, each before those after it that have fewer steps to go.
        def nodes_of(branches: Branches&, root: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while listed < nodes.count |nodes: darray[i64] = [root], met: NumberMap = NumberMaps::empty(), listed: usize = 0| -> nodes:
                _ = |nodes, met|
                    shown = BranchPlans::shown_after(branches, nodes[listed])
                    for child in branches.edges.children[shown.first:shown.end] |nodes, met|:
                        continue if NumberMaps::holds(&met, child)
                        NumberMaps::put(&met, child, 1)
                        nodes.push(child)
                listed <- listed + 1

    public:
        # Lists the plan of a node, made from the caller's class, after the plans that follow it. Equal plans are one object.
        def list_tree(branches: Branches&, asked: BranchObjects, make: py::Object, root: i64, plans: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            nodes: darray[i64] = nodes_of(branches, root)
            for back in 1..=nodes.count |places: NumberMap = NumberMaps::empty()|:
                node: i64 = nodes[nodes.count - back]
                plan: py::Object = try made(branches, asked, make, plans, &places, node)
                defer block:
                    Py_DecRef(plan)
                raise NumberingError.Raised if PyList_Append(plans, plan) != 0
                NumberMaps::put(&places, node, back.i64() - 1)

        # Writes for each outcome its chance and the belief that it leaves, and gives the reward to expect.
        def outcomes(asked: BranchObjects, belief: ReadBelief&, act: i64, into: py::Object) -> f64 error[BranchingError] can[BranchingWorld, Memory.Allocate, Abort.Panic]:
            moves: mutable ShownMoves = ShownBeliefs::moves()
            split: mutable SplitBelief = ShownBeliefs::split()
            try ShownBeliefs::split_by(&split, &moves, belief.places[:], belief.weights[:], act)
            catch write_parts(asked, &split, &moves, into):
                _: split.reward
                error _: raise BranchingError.Stopped

        def left(asked: BranchObjects, belief: ReadBelief&, act: i64, outcome: i64, into: py::Object) -> void error[BranchingError] can[BranchingWorld, Memory.Allocate, Abort.Panic]:
            held: mutable HeldBelief = ShownBeliefs::held()
            _ = |held|
                moves: mutable ShownMoves = ShownBeliefs::moves()
                split: mutable SplitBelief = ShownBeliefs::split()
                try ShownBeliefs::narrow(&held, &split, &moves, belief.places[:], belief.weights[:], act, outcome)
            catch BranchLabels::write(asked, held.places[:], held.weights[:], into):
                _: return
                error _: raise BranchingError.Stopped

    private:
        def write_parts(asked: BranchObjects, split: SplitBelief&, moves: ShownMoves&, into: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for group in 0..<split.groups.count.i64() |held: HeldBelief = ShownBeliefs::held()|:
                ShownBeliefs::gather(&held, split, moves, group)
                belief: py::Object = get PyDict_New() else raise NumberingError.Raised
                defer block:
                    Py_DecRef(belief)
                try BranchLabels::write(asked, held.places[:], held.weights[:], belief)
                part: py::Object = try BranchLabels::with_number(split.groups[group].chance, belief)
                defer block:
                    Py_DecRef(part)
                raise NumberingError.Raised if PyDict_SetItem(into, (try BranchLabels::outcome(asked, split.groups[group].outcome)), part) != 0

def objects(asked: py::Object) -> BranchObjects error[BranchingError]:
    catch BranchLabels::of(asked):
        found: found
        error _: raise BranchingError.Stopped

def read(asked: BranchObjects, belief: py::Object) -> ReadBelief error[BranchingError] can[Memory.Allocate, Abort.Panic]:
    catch BranchLabels::read(asked, belief):
        found: found
        error _: raise BranchingError.Stopped

def numbers(asked: BranchObjects, act: py::Object, outcome: py::Object) -> (act: i64, outcome: i64) error[NumberingError]:
    (try BranchLabels::action_number(asked, act), try BranchLabels::outcome_number(asked, outcome))
