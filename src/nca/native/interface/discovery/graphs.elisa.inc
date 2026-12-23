"""
The C interface of graphs of learned parts (THEORY §36.11, §36.55): the order in which they are kept, and trees as tables.

Nodes have numbers from 0. `ends` says for each node where its parts end in `parts`, those of node 0 beginning at 0.
`graph_order` writes to `order` every node that `roots` are made of and they themselves, each once, after its parts and these
in their order, and `count` tells how many. `tree_order` writes the nodes of the tree whose root is node 0 by their depth, which
is how a table of the tree has them; `count` is as above. `order` has room for all nodes.

`tree_check` takes such a table: the feature that each node asks, -1 for none, of `known` ones, and the children of each node.

Status 20 says that lengths do not belong together or a node is none of these, and 228 that a node is made of itself, that a
node of a tree has several parents, or that one of a table leads to itself or back. 229 says that a table has no nodes or that
one of them asks a feature that there is not.
"""
include "../../learning/graphs.elisa.inc"

# The nodes in the order in which they were kept.
struct KeptOrder:
    nodes: mutable darray[i64]

module GraphInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Circular: i32 = 228
        const Table: i32 = 229

        def sound(parts: view[i64], ends: view[i64]) -> bool can[Abort.Panic]:
            return false if any part in parts where part < 0 or part >= ends.len.i64()
            for end in ends |last: i64 = 0| -> last == parts.len.i64():
                return false if end < last or end > parts.len.i64()
                last <- end

        def rows(parts: view[i64], ends: view[i64]) -> NumberRows can[Memory.Allocate, Abort.Panic]:
            for node, end in ends.enumerate() |rows: NumberRows = Rows::empty()| -> rows:
                Rows::add(&rows, parts[(ends[node - 1] if node > 0 else 0):end])

        def status(reason: GraphError) -> i32:
            Table if reason == GraphError.Malformed else Circular

        def given(nodes: view[i64], order: mutable view[i64], count: mutable view[i64]) -> i32 can[Abort.Panic]:
            count[0] <- nodes.len.i64()
            for at, node in nodes.enumerate() |order| -> Success:
                order[at] <- node

        handler static ListedParts(parts: view[i64], ends: view[i64]) for GraphLinks:
            def parts(node: i64, found: mutable darray[i64]&) -> i64:
                found.extend(parts[(ends[node - 1] if node > 0 else 0):ends[node]])
                0

        handler static ListedOrder(kept: mutable KeptOrder&) for GraphKeeper:
            def keep(node: i64) -> i64:
                kept.nodes.push(node)
                0

    public:
        def order(roots: view[i64], parts: view[i64], ends: view[i64], order: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if count.len != 1 or order.len < ends.len or not sound(parts, ends) or any root in roots where root < 0 or root >= ends.len.i64()
            kept: mutable KeptOrder = KeptOrder{nodes: []}
            can GraphLinks with ListedParts(parts, ends):
                can GraphKeeper with ListedOrder(&kept):
                    catch GraphWalks::keep(roots):
                        _: given(kept.nodes[:], order, count)
                        error reason: status(reason)

        def tree(parts: view[i64], ends: view[i64], order: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if count.len != 1 or ends.len == 0 or order.len < ends.len or not sound(parts, ends)
            can GraphLinks with ListedParts(parts, ends):
                catch TreeTables::of(0):
                    table: given(table.nodes[:], order, count)
                    error reason: status(reason)

        def check(features: view[i64], known: i64, parts: view[i64], ends: view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if features.len != ends.len or not sound(parts, ends)
            children: NumberRows = rows(parts, ends)
            catch TreeTables::check(features, known, &children):
                _: Success
                error reason: status(reason)

export fn elisa_agent_graph_order(roots: view[i64], parts: view[i64], ends: view[i64], order: mutable view[i64], count: mutable view[i64]) -> i32 = GraphInterface::order
export fn elisa_agent_tree_order(parts: view[i64], ends: view[i64], order: mutable view[i64], count: mutable view[i64]) -> i32 = GraphInterface::tree
export fn elisa_agent_tree_check(features: view[i64], known: i64, parts: view[i64], ends: view[i64]) -> i32 = GraphInterface::check
