"""
The C interface of the states that a tree learned to tell apart, as a type of their own (THEORY §36.8, `discovery/`).

`tree_states` gives each node its state. `written` has labels as canonical JSON, one after another, and `ends` where each
ends: for each node first the label that it answers and then those of its cases. `counts` has how many of its cases have each,
whatever stands with the first, and `nodes` where the labels of each node end. Nodes of which all this is the same, in
whatever order, are one state. `codes` gets the state of each node, and `meaning` what the type of the states means, as
canonical JSON; `target` is what the tree answers, a type written so. `sizes` gets how many states and how many bytes there
are, and status 87 says that the bytes do not fit.
"""
include "../../discovery/states.elisa.inc"

module StatesInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87
        const Malformed: i32 = 200

        # Whether each end is after the one before it, and the last that of everything.
        def follow_on(ends: view[i64], count: usize) -> bool can[Abort.Panic]:
            for end in ends |last: i64 = 0| -> last == count.i64():
                return false if end <= last
                last <- end

        def given(coded: TreeStates&, target: view[u8], codes: mutable view[i64], meaning: mutable view[u8], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            text: darray[u8] = StateCodes::meaning(coded, target)
            sizes[0] <- coded.states.ends.count.i64()
            sizes[1] <- text.count.i64()
            return Small if meaning.len < text.count
            for node, code in coded.codes.enumerate() |codes|:
                codes[node] <- code
            for place, byte in text.enumerate() |meaning| -> Success:
                meaning[place] <- byte

    public:
        def code(written: view[u8], ends: view[i64], counts: view[i64], nodes: view[i64], target: view[u8], codes: mutable view[i64], meaning: mutable view[u8], sizes: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if counts.len != ends.len or codes.len != nodes.len or sizes.len != 2
            return Malformed if target.len == 0 or not follow_on(ends, written.len) or not follow_on(nodes, ends.len)
            labels: NodeLabels = NodeLabels{texts: WrittenKeys{bytes: written.clone(), ends: ends.clone()}, counts: counts.clone(), ends: nodes.clone()}
            catch StateCodes::coded(&labels):
                coded: given(&coded, target, codes, meaning, sizes)
                error _: Malformed

export fn elisa_agent_tree_states(written: view[u8], ends: view[i64], counts: view[i64], nodes: view[i64], target: view[u8], codes: mutable view[i64], meaning: mutable view[u8], sizes: mutable view[i64]) -> i32 = StatesInterface::code
