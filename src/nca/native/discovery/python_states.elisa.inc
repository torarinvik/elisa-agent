"""The nodes of a Python caller's tree, whose states become a type (THEORY §36.8), and as they are stored."""
include "./states.elisa.inc"
include "../credit/calls.elisa.inc"
include "../credit/python_refusals.elisa.inc"
include "../packages/python_stored.elisa.inc"

extern PyDict_Values(value: py::Object) -> py::Object?

module PythonStates:
    private:
        # Has Python raise why a label cannot be written, by a tuple of what is raised for one that is of none of the types, one
        # that is not finite, and one whose tuples lie in one another too deeply.
        def refuse(refusals: py::Object, reason: ValueTextError) -> void error[NumberingError]:
            match reason:
                ValueTextError.Raised: raise NumberingError.Raised
                ValueTextError.Unsupported: try PythonRefusals::refuse(try PythonValues::item(refusals, 0))
                ValueTextError.Infinite: try PythonRefusals::refuse(try PythonValues::item(refusals, 1))
                ValueTextError.Deep: try PythonRefusals::refuse(try PythonValues::item(refusals, 2))

        def write(texts: mutable WrittenKeys&, value: py::Object, kinds: view[py::Object], refusals: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            catch ValueTexts::add(value, kinds, &texts.bytes):
                _: texts.ends.push(texts.bytes.count.i64())
                error reason: try refuse(refusals, reason)

        def written(value: py::Object, kinds: view[py::Object], refusals: py::Object) -> WrittenKeys error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            texts: mutable WrittenKeys = WrittenKeys{bytes: [], ends: []}
            _ = |texts|
                try write(&texts, value, kinds, refusals)
            texts

        # Adds the label that a node answers and those of its cases with their counts.
        def add_labels(labels: mutable NodeLabels&, node: py::Object, kinds: view[py::Object], refusals: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            _ = |labels|
                counts: py::Object = try PythonCalls::part(node, "counts")
                defer block:
                    Py_DecRef(counts)
                chosen: py::Object = try PythonCalls::part(node, "fallback")
                defer block:
                    Py_DecRef(chosen)
                try write(&labels.texts, chosen, kinds, refusals)
                labels.counts.push(0)
                for at in 0..<PyTuple_Size(counts) |labels|:
                    pair: py::Object = try PythonValues::item(counts, at)
                    try write(&labels.texts, (try PythonValues::item(pair, 0)), kinds, refusals)
                    labels.counts.push(try PythonValues::whole(try PythonValues::item(pair, 1)))
            labels.ends.push(labels.texts.ends.count.i64())

        # Adds the children of a node that are not listed yet.
        def add_children(nodes: py::Object, known: py::Object, node: py::Object) -> void error[NumberingError]:
            children: py::Object = try PythonCalls::part(node, "children")
            defer block:
                Py_DecRef(children)
            below: py::Object = get PyDict_Values(children) else raise NumberingError.Raised
            defer block:
                Py_DecRef(below)
            for at in 0..<PyList_Size(below).i64():
                _ = try PythonCalls::numbered((try PythonCalls::listed(below, at)), known, nodes)

    public:
        # Lists the nodes of a tree, a parent before its children, and gives their labels. `known` gets the number of each.
        def labels_of(root: py::Object, nodes: py::Object, known: py::Object, kinds: view[py::Object], refusals: py::Object) -> NodeLabels error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            _ = try PythonCalls::numbered(root, known, nodes)
            nothing: NodeLabels = NodeLabels{texts: WrittenKeys{bytes: [], ends: []}, counts: [], ends: []}
            while at < PyList_Size(nodes).i64() |labels: NodeLabels = nothing, at: i64 = 0| -> labels:
                _ = |labels|
                    node: py::Object = try PythonCalls::listed(nodes, at)
                    try add_labels(&labels, node, kinds, refusals)
                    try add_children(nodes, known, node)
                at <- at + 1

        # Gives each node its state in a dictionary, and says what the type of the states means.
        def coded(root: py::Object, target: py::Object, codes: py::Object, kinds: view[py::Object], refusals: py::Object) -> darray[u8] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            nodes: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(nodes)
            labels: NodeLabels = try labels_of(root, nodes, codes, kinds, refusals)
            catch StateCodes::coded(&labels):
                states:
                    for node, code in states.codes.enumerate():
                        number: py::Object = try PythonCalls::integer(code)
                        defer block:
                            Py_DecRef(number)
                        raise NumberingError.Raised if PyDict_SetItem(codes, (try PythonCalls::listed(nodes, node.i64())), number) != 0
                    StateCodes::meaning(&states, (try written(target, kinds, refusals)).bytes[:])
                error _: raise NumberingError.Malformed
