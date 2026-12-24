"""
The states that a tree learned to tell apart, as a type of their own (THEORY §36.8): how many cases of each label came to a
node, and the label that it answers.

A node is written as canonical JSON, an object with the label `chosen` and the `counts`, a list of pairs of a label and its
count, in the order of the bytes that each label is written as. Nodes that are written alike are one state, and the states
are numbered in the order of these bytes, so that neither depends on the order of the cases or of the nodes.
"""
include "./quotients.elisa.inc"

# The labels of nodes as canonical JSON: for each node first the one that it answers, then those of its cases. `counts` has a
# number for each label, whatever stands with the first, and `ends` where the labels of each node end.
struct NodeLabels:
    texts: mutable WrittenKeys
    counts: mutable darray[i64]
    ends: mutable darray[i64]

# The state of each node, and the states as they are written.
struct TreeStates:
    codes: darray[i64]
    states: WrittenKeys

module StateCodes:
    private:
        def spelled[@storage](texts: WrittenKeys& @storage, place: i64) -> view[u8] @storage can[Abort.Panic]:
            texts.bytes[(texts.ends[place - 1] if place > 0 else 0):texts.ends[place]]

        def label_before(left: WrittenKey, right: WrittenKey) -> bool can[Abort.Panic]:
            CanonicalJson::before(left.bytes, right.bytes)

        # The places of the labels of a node, but for the one that it answers, in the order of their bytes.
        def ordered(labels: NodeLabels&, first: i64, end: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            keys: mutable darray[WrittenKey] = [WrittenKey{bytes: spelled(&labels.texts, place), number: place} for place in first + 1..<end]
            sort[WrittenKey](keys, label_before)
            [key.number for key in keys]

        def add_node(text: mutable darray[u8]&, labels: NodeLabels&, first: i64, end: i64) -> void can[Memory.Allocate, Abort.Panic]:
            text.extend("{\"chosen\":"[:])
            text.extend(spelled(&labels.texts, first))
            text.extend(",\"counts\":["[:])
            for at, place in ordered(labels, first, end).enumerate() |text|:
                text.extend(",["[:] if at > 0 else "["[:])
                text.extend(spelled(&labels.texts, place))
                text.push(44)
                text.extend(CanonicalJson::whole_digits(labels.counts[place].u64())[:])
                text.push(93)
            text.extend("]}"[:])

        def sound(labels: NodeLabels&) -> bool can[Abort.Panic]:
            for end in labels.ends |last: i64 = 0| -> last == labels.texts.ends.count.i64() and labels.counts.count == labels.texts.ends.count:
                return false if end <= last or end > labels.texts.ends.count.i64()
                last <- end

    public:
        # The state of each node. The counts are from nought on, and each node has a label that it answers.
        def coded(labels: NodeLabels&) -> TreeStates error[DecoderError] can[Memory.Allocate, Abort.Panic]:
            raise DecoderError.Malformed if not sound(labels) or any count in labels.counts where count < 0
            nodes: WrittenKeys =
                for end in labels.ends |nodes: WrittenKeys = WrittenKeys{bytes: [], ends: []}, first: i64 = 0| -> nodes:
                    add_node(&nodes.bytes, labels, first, end)
                    nodes.ends.push(nodes.bytes.count.i64())
                    first <- end
            for node in Quotients::ordered(&nodes) |codes: darray[i64] = [0 for _ in labels.ends], states: WrittenKeys = WrittenKeys{bytes: [], ends: []}, last: i64 = -1| -> TreeStates{codes: codes, states: states}:
                if last < 0 or CanonicalJson::before(spelled(&nodes, last), spelled(&nodes, node)):
                    states.bytes.extend(spelled(&nodes, node))
                    states.ends.push(states.bytes.count.i64())
                codes[node] <- states.ends.count.i64() - 1
                last <- node

        # What the type of the states means: canonical JSON with the states and the type that the tree answers, which is given as
        # it is written.
        def meaning(coded: TreeStates&, target: view[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            text: mutable darray[u8] = "{\"format\":\"empirical-node-counts-v1\",\"states\":["[:].clone()
            _ = |text|
                for state in 0..<coded.states.ends.count.i64() |text|:
                    text.push(44) if state > 0
                    text.extend(spelled(&coded.states, state))
                text.extend("],\"target\":"[:])
                text.extend(target)
                text.push(125)
            text
