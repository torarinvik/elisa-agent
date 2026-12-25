"""
Graphs of learned parts: the order in which they are kept, and trees as tables (THEORY §36.11, §36.34, §36.55).

A node is a number that the caller gives. The caller says which nodes one is made of, and keeps each node once all of these are
kept. A node that several others are made of is kept once.
"""
include "../planner/rows.elisa.inc"
include "../public/learned/graph_types.elisa"

module GraphWalks:
    private:
        const Open: i64 = 1
        const Kept: i64 = 2

        # A node to go to, or with a part of 1 to leave.
        def pushed(pending: mutable darray[i64], nodes: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for back in 0..<nodes.len |pending|:
                pending <- pending.push(2 * nodes[nodes.len - 1 - back])
            pending

    public:
        # The parts of a node as its caller has them.
        def parts_of(node: i64) -> darray[i64] error[GraphError] can[GraphLinks, Memory.Allocate]:
            parts: mutable darray[i64] = []
            _ = |parts|
                try GraphLinks.parts(node, &parts)
            parts

        # Has every node kept that the roots are made of, and they themselves, each after its parts and these in their order.
        def keep(roots: view[i64]) -> void error[GraphError] can[GraphLinks, GraphKeeper, Memory.Allocate, Abort.Panic]:
            pending: mutable darray[i64] = pushed([], roots)
            states: mutable NumberMap = NumberMaps::empty()
            while pending.count > 0 |pending, states|:
                entry: i64 = pending.pop()
                node: i64 = entry / 2
                state: i64 = NumberMaps::found(&states, node, 0)
                if entry % 2 == 1:
                    try GraphKeeper.keep(node)
                    NumberMaps::put(&states, node, Kept)
                elif state != Kept:
                    raise GraphError.Cycle if state == Open
                    NumberMaps::put(&states, node, Open)
                    pending <- pending.push(entry + 1)
                    parts: darray[i64] = try parts_of(node)
                    pending <- pushed(pending, parts[:])

module TreeTables:
    private:
        # Adds the children of a node to a table, and where they stand in it.
        def add_children(table: mutable TreeTable&, places: mutable NumberMap&, children: view[i64]) -> void error[GraphError] can[Memory.Allocate, Abort.Panic]:
            for child in children |table, places|:
                raise GraphError.Shared if NumberMaps::holds(places, child)
                NumberMaps::put(places, child, table.nodes.count.i64())
                table.nodes.push(child)

    public:
        # The table of a tree, its root first and its nodes by their depth.
        def of(root: i64) -> TreeTable error[GraphError] can[GraphLinks, Memory.Allocate, Abort.Panic]:
            places: mutable NumberMap = NumberMaps::empty()
            NumberMaps::put(&places, root, 0)
            while at < table.nodes.count |table: TreeTable = TreeTable{nodes: [root], firsts: []}, at: usize = 0, places| -> table:
                _ = |table, places|
                    children: darray[i64] = try GraphWalks::parts_of(table.nodes[at])
                    table.firsts.push(table.nodes.count.i64())
                    try add_children(&table, &places, children[:])
                at <- at + 1

        # Whether a table that was kept has nodes, asks only features that there are, -1 for none, and leads only forward.
        def check(features: view[i64], known: i64, children: NumberRows&) -> void error[GraphError] can[Abort.Panic]:
            raise GraphError.Malformed if features.len == 0 or any feature in features where feature < -1 or feature >= known
            for node in 0..<features.len.i64():
                raise GraphError.Backward if any child in Rows::row(children, node) where child <= node or child >= features.len.i64()
