"""Graphs of learned parts of a Python caller (THEORY §36.11, §36.34, §36.55), whose nodes are told apart as objects."""
include "./graphs.elisa.inc"
include "../credit/calls.elisa.inc"
include "../credit/python_refusals.elisa.inc"
include "../packages/python_stored.elisa.inc"

extern PyDict_Next(value: py::Object, place: mutable isize&, key: mutable py::Object&, item: mutable py::Object&) -> i32
extern PyLong_AsLongLongAndOverflow(value: py::Object, overflow: mutable i32&) -> i64
extern PyObject_SetAttrString(value: py::Object, name: cstr, item: py::Object) -> i32
extern PyDict_SetItemString(value: py::Object, key: cstr, item: py::Object) -> i32
extern PyDict_GetItemString(value: py::Object, key: cstr) -> py::Object?
extern PyDict_Values(value: py::Object) -> py::Object?
extern PyDict_Contains(value: py::Object, key: py::Object) -> i32
extern PyLong_FromVoidPtr(value: py::Object) -> py::Object?
extern Py_Is(first: py::Object, second: py::Object) -> i32

# What the tuple of a caller holds whose graph is kept.
const enum GraphHeld of i64:
    # What gives a tuple of the parts of a node, and what keeps a node, given it and a list of what its parts were kept as.
    Parts = 0
    Keep = 1
    # What is raised for a node that is made of itself.
    Cycle = 2

# What the tuple of a caller holds whose tree is kept or read.
const enum TreeHeld of i64:
    # The types of the values, as `StoredValues` has them.
    Kinds = 0
    # What is raised for a value that cannot be written or read, for a number that is infinite and for one too deep.
    Refusals = 1
    # What is raised for a node that has two parents, for one that leads back, for a table that has no nodes, that is no table or
    # that asks a feature that there is not, and for a key that comes twice.
    Shared = 4
    Backward = 5
    Table = 6
    Twice = 7
    # What makes a node of the label it answers and its counts, a tuple of pairs.
    Make = 8

module PythonGraphs:
    private:
        def held(caller: py::Object, place: i64) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.isize())

        # Adds the number of a node, which is that of its place among those met.
        def node_number(node: py::Object, nodes: py::Object, numbers: py::Object) -> i64 error[NumberingError]:
            address: py::Object = get PyLong_FromVoidPtr(node) else raise NumberingError.Raised
            defer block:
                Py_DecRef(address)
            found: i64 = try PythonValues::value_number(address, numbers, PyList_Size(nodes).i64())
            raise NumberingError.Raised if found == PyList_Size(nodes).i64() and PyList_Append(nodes, node) != 0
            found

    public:
        # The number of each node of a tuple.
        def add_all(given: py::Object, nodes: py::Object, numbers: py::Object, found: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(given) |found|:
                found.push(try node_number((try PythonValues::item(given, at)), nodes, numbers))
            raise NumberingError.Raised if PyErr_Occurred() != null

        def all_numbers(given: py::Object, nodes: py::Object, numbers: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            found: mutable darray[i64] = []
            _ = |found|
                try add_all(given, nodes, numbers, &found)
            found

        def add_parts(caller: py::Object, nodes: py::Object, numbers: py::Object, node: i64, found: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            given: py::Object = get PyObject_CallOneArg((try held(caller, GraphHeld.Parts.i64())), (try PythonCalls::listed(nodes, node))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            try add_all(given, nodes, numbers, found)

        def parts_of(caller: py::Object, nodes: py::Object, numbers: py::Object, node: i64) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            parts: mutable darray[i64] = []
            _ = |parts|
                try add_parts(caller, nodes, numbers, node, &parts)
            parts

        # Has a node kept, and what it was kept as put under its number.
        def keep(caller: py::Object, nodes: py::Object, numbers: py::Object, kept: py::Object, node: i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            given: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            _ =
                parts: darray[i64] = try parts_of(caller, nodes, numbers, node)
                try add_kept(kept, parts[:], given)
            made: py::Object = try PythonCalls::called((try held(caller, GraphHeld.Keep.i64())), (try PythonCalls::listed(nodes, node)), given)
            defer block:
                Py_DecRef(made)
            place: py::Object = try PythonCalls::integer(node)
            defer block:
                Py_DecRef(place)
            raise NumberingError.Raised if PyDict_SetItem(kept, place, made) != 0

        # Adds what nodes were kept as to a list.
        def add_kept(kept: py::Object, nodes: view[i64], given: py::Object) -> void error[NumberingError]:
            for node in nodes:
                place: py::Object = try PythonCalls::integer(node)
                defer block:
                    Py_DecRef(place)
                raise NumberingError.Raised if PyList_Append(given, (get PyDict_GetItemWithError(kept, place) else raise NumberingError.Raised)) != 0

        # Adds the export at a place of each scope of a tuple to a list. `unaligned` is what is raised where there are not `count` of
        # both (any number of them for a count below 0), and `outside` for a place that a scope does not have.
        def exports(scopes: py::Object, places: py::Object, count: i64, whole: py::Object, unaligned: py::Object, outside: py::Object, found: py::Object) -> void error[NumberingError]:
            if PyTuple_Size(places) != PyTuple_Size(scopes) or (count >= 0 and PyTuple_Size(scopes).i64() != count):
                try PythonRefusals::refuse(unaligned)
            for at in 0..<PyTuple_Size(scopes):
                exports_there: py::Object = try PythonValues::item(scopes, at)
                place: i64 = try whole_place((try PythonValues::item(places, at)), whole)
                if place < 0 or place >= PyTuple_Size(exports_there).i64():
                    try PythonRefusals::refuse(outside)
                raise NumberingError.Raised if PyList_Append(found, (try PythonValues::item(exports_there, place.isize()))) != 0

        # An integer from nought on, or -1 for anything else. A truth value is no place. `whole` is Python's type of integers.
        def whole_place(value: py::Object, whole: py::Object) -> i64 error[NumberingError]:
            _ =
                kind: py::Object = get PyObject_Type(value) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(kind)
                return -1 if Py_Is(kind, whole) == 0
            overflow: mutable i32 = 0
            place: i64 = PyLong_AsLongLongAndOverflow(value, &overflow)
            place if overflow == 0 and place >= 0 else -1

module PythonTrees:
    private:
        # The place of the type of lists among those that the caller names. That of dictionaries is before it.
        const ListKind: usize = 7

        def held(caller: py::Object, place: TreeHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def kinds_of(caller: py::Object) -> darray[py::Object] error[NumberingError] can[Memory.Allocate]:
            kinds: py::Object = try held(caller, TreeHeld.Kinds)
            for at in 0..<PyTuple_Size(kinds) |found: darray[py::Object] = []| -> found:
                found.push(try PythonValues::item(kinds, at))

        # Has Python raise why a value is not written or read.
        def refuse(caller: py::Object, reason: ValueTextError) -> void error[NumberingError]:
            place: i64 =
                match reason:
                    ValueTextError.Raised: raise NumberingError.Raised
                    ValueTextError.Unsupported: TreeHeld.Refusals.i64()
                    ValueTextError.Infinite: TreeHeld.Refusals.i64() + 1
                    ValueTextError.Deep: TreeHeld.Refusals.i64() + 2
            try PythonRefusals::refuse(try PythonValues::item(caller, place.isize()))

        def stored(caller: py::Object, kinds: view[py::Object], value: py::Object) -> py::Object error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            catch StoredValues::stored(value, kinds):
                made: return made
                error reason: try refuse(caller, reason)
            raise NumberingError.Raised

        def restored(caller: py::Object, kinds: view[py::Object], value: py::Object) -> py::Object error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            catch StoredValues::restored(value, kinds):
                made: return made
                error reason: try refuse(caller, reason)
            raise NumberingError.Raised

        # Adds a pair of a value and an integer to a list, the value in the form in which it is stored.
        def add_pair(pairs: py::Object, value: py::Object, number: py::Object) -> void error[NumberingError]:
            pair: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            raise NumberingError.Raised if PyList_Append(pair, value) != 0 or PyList_Append(pair, number) != 0 or PyList_Append(pairs, pair) != 0

        # Puts a value under a name in a dictionary, which then has it alone.
        def put(row: py::Object, name: cstr, value: py::Object) -> void error[NumberingError]:
            defer block:
                Py_DecRef(value)
            raise NumberingError.Raised if PyDict_SetItemString(row, name, value) != 0

        def store_counts(caller: py::Object, kinds: view[py::Object], node: py::Object, pairs: py::Object) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            counts: py::Object = try PythonCalls::part(node, "counts")
            defer block:
                Py_DecRef(counts)
            for at in 0..<PyTuple_Size(counts):
                pair: py::Object = try PythonValues::item(counts, at)
                label: py::Object = try stored(caller, kinds, (try PythonValues::item(pair, 0)))
                defer block:
                    Py_DecRef(label)
                try add_pair(pairs, label, (try PythonValues::item(pair, 1)))

        # Adds the keys that lead on from a node, each with the place that its child has in the table.
        def store_children(caller: py::Object, kinds: view[py::Object], node: py::Object, first: i64, pairs: py::Object) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            children: py::Object = try PythonCalls::part(node, "children")
            defer block:
                Py_DecRef(children)
            place: mutable isize = 0
            key: mutable py::Object = children
            child: mutable py::Object = children
            while PyDict_Next(children, &place, &key, &child) != 0 |at: i64 = first, place, key, child|:
                number: py::Object = try PythonCalls::integer(at)
                defer block:
                    Py_DecRef(number)
                label: py::Object = try stored(caller, kinds, key)
                defer block:
                    Py_DecRef(label)
                try add_pair(pairs, label, number)
                at <- at + 1

        # An empty list under a name in a dictionary, which has it.
        def listed_under(row: py::Object, name: cstr) -> py::Object error[NumberingError]:
            try put(row, name, (get PyList_New(0) else raise NumberingError.Raised))
            try member(row, name)

        def store_node(caller: py::Object, kinds: view[py::Object], node: py::Object, first: i64, row: py::Object) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            _ =
                fallback: py::Object = try PythonCalls::part(node, "fallback")
                defer block:
                    Py_DecRef(fallback)
                try put(row, "chosen", (try stored(caller, kinds, fallback)))
            try put(row, "feature", (try PythonCalls::part(node, "feature")))
            try store_counts(caller, kinds, node, (try listed_under(row, "counts")))
            try store_children(caller, kinds, node, first, (try listed_under(row, "children")))

        def member(row: py::Object, name: cstr) -> py::Object error[NumberingError]:
            text: py::Object = get PyUnicode_FromString(name) else raise NumberingError.Raised
            defer block:
                Py_DecRef(text)
            get PyDict_GetItemWithError(row, text) else raise NumberingError.Raised

        def pair_in(pairs: py::Object, at: isize) -> py::Object error[NumberingError]:
            try PythonCalls::listed(pairs, at.i64())

        def is_a(value: py::Object, kind: py::Object) -> bool error[NumberingError]:
            own: py::Object = get PyObject_Type(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(own)
            Py_Is(own, kind) != 0

        def are_pairs(pairs: py::Object, kinds: view[py::Object]) -> bool error[NumberingError] can[Abort.Panic]:
            return false if not (try is_a(pairs, kinds[ListKind]))
            for at in 0..<PyList_Size(pairs):
                pair: py::Object = try PythonCalls::listed(pairs, at.i64())
                return false if not (try is_a(pair, kinds[ListKind])) or PyList_Size(pair) != 2
            true

        def has_pairs(row: py::Object, name: cstr, kinds: view[py::Object]) -> bool error[NumberingError] can[Abort.Panic]:
            try are_pairs((get PyDict_GetItemString(row, name) else return false), kinds)

        # Whether what was stored is a list of dictionaries that have all that `store_node` writes.
        def shaped(rows: py::Object, kinds: view[py::Object]) -> bool error[NumberingError] can[Abort.Panic]:
            return false if not (try is_a(rows, kinds[ListKind]))
            for at in 0..<PyList_Size(rows):
                row: py::Object = try PythonCalls::listed(rows, at.i64())
                return false if not (try is_a(row, kinds[ListKind - 1]))
                return false if PyDict_GetItemString(row, "chosen") == null or PyDict_GetItemString(row, "feature") == null
                return false if not (try has_pairs(row, "counts", kinds)) or not (try has_pairs(row, "children", kinds))
            true

        def restored_counts(caller: py::Object, kinds: view[py::Object], row: py::Object) -> py::Object error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            pairs: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pairs)
            for at in 0..<PyList_Size(try member(row, "counts")):
                pair: py::Object = try pair_in((try member(row, "counts")), at)
                label: py::Object = try restored(caller, kinds, (try PythonCalls::listed(pair, 0)))
                defer block:
                    Py_DecRef(label)
                try PythonCalls::append_new(pairs, (try PythonCalls::pair(label, (try PythonCalls::listed(pair, 1)))))
            get PySequence_Tuple(pairs) else raise NumberingError.Raised

        def restored_node(caller: py::Object, kinds: view[py::Object], row: py::Object) -> py::Object error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            label: py::Object = try restored(caller, kinds, (try member(row, "chosen")))
            defer block:
                Py_DecRef(label)
            counts: py::Object = try restored_counts(caller, kinds, row)
            defer block:
                Py_DecRef(counts)
            try PythonCalls::called((try held(caller, TreeHeld.Make)), label, counts)

        # The feature that a kept node asks, -1 for none, and -2 for what is no place.
        def feature_place(row: py::Object, whole: py::Object) -> i64 error[NumberingError]:
            place: i64 =
                feature: py::Object = try member(row, "feature")
                return -1 if Py_IsNone(feature) != 0
                try PythonGraphs::whole_place(feature, whole)
            place if place >= 0 else -2

        # The places that a kept node leads to, -1 for what is no place.
        def child_places(row: py::Object, whole: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            pairs: py::Object = try member(row, "children")
            for at in 0..<PyList_Size(pairs) |places: darray[i64] = []| -> places:
                places.push(try PythonGraphs::whole_place((try PythonCalls::listed((try pair_in(pairs, at)), 1)), whole))

        # What a table of kept nodes says of features and children.
        def links(rows: py::Object, whole: py::Object) -> (features: darray[i64], children: NumberRows) error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyList_Size(rows) |features: darray[i64] = [], children: NumberRows = Rows::empty()| -> (features, children):
                features.push(try feature_place((try PythonCalls::listed(rows, at.i64())), whole))
                places: darray[i64] = try child_places((try PythonCalls::listed(rows, at.i64())), whole)
                Rows::add(&children, places[:])

        # Gives each node the feature that it asks, and leads its keys to its children.
        def join(caller: py::Object, kinds: view[py::Object], rows: py::Object, nodes: py::Object, children: NumberRows&) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            for node in 0..<PyList_Size(rows):
                pairs: py::Object = try member((try PythonCalls::listed(rows, node.i64())), "children")
                raise NumberingError.Raised if PyObject_SetAttrString((try PythonCalls::listed(nodes, node.i64())), "feature", (try member((try PythonCalls::listed(rows, node.i64())), "feature"))) != 0
                leading: py::Object = try PythonCalls::part((try PythonCalls::listed(nodes, node.i64())), "children")
                defer block:
                    Py_DecRef(leading)
                for at in 0..<PyList_Size(pairs):
                    key: py::Object = try restored(caller, kinds, (try PythonCalls::listed((try pair_in(pairs, at)), 0)))
                    defer block:
                        Py_DecRef(key)
                    if PyDict_Contains(leading, key) == 1:
                        try PythonRefusals::refuse(try held(caller, TreeHeld.Twice))
                    child: py::Object = try PythonCalls::listed(nodes, Rows::at(children, node.i64(), at.i64()))
                    raise NumberingError.Raised if PyDict_SetItem(leading, key, child) != 0

        def refuse_links(caller: py::Object, reason: GraphError) -> void error[NumberingError]:
            try PythonRefusals::refuse(try held(caller, (TreeHeld.Backward if reason == GraphError.Backward else TreeHeld.Table)))

        # Where the children of each node stand, once the table is known to be that of a tree.
        def checked(caller: py::Object, rows: py::Object, features: i64, whole: py::Object) -> NumberRows error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            asked, children = try links(rows, whole)
            catch TreeTables::check(asked[:], features, &children):
                _: children
                error reason:
                    try refuse_links(caller, reason)
                    children

    public:
        # Adds the children of a node, which its keys lead to.
        def add_children(nodes: py::Object, numbers: py::Object, node: i64, found: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            children: py::Object = try PythonCalls::part((try PythonCalls::listed(nodes, node)), "children")
            defer block:
                Py_DecRef(children)
            values: py::Object = get PyDict_Values(children) else raise NumberingError.Raised
            defer block:
                Py_DecRef(values)
            given: py::Object = get PySequence_Tuple(values) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            try PythonGraphs::add_all(given, nodes, numbers, found)

        # Adds the nodes of a table to a list as they are stored.
        def write(caller: py::Object, table: TreeTable&, nodes: py::Object, rows: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kinds: darray[py::Object] = try kinds_of(caller)
            for at, node in table.nodes.enumerate():
                try PythonCalls::append_new(rows, (get PyDict_New() else raise NumberingError.Raised))
                try store_node(caller, kinds[:], (try PythonCalls::listed(nodes, node)), table.firsts[at], (try PythonCalls::listed(rows, at.i64())))

        # Adds the nodes that a stored table has to a list, joined, the root first. `features` tells how many features there are.
        def read(caller: py::Object, rows: py::Object, features: i64, whole: py::Object, nodes: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kinds: darray[py::Object] = try kinds_of(caller)
            if not (try shaped(rows, kinds[:])):
                try PythonRefusals::refuse(try held(caller, TreeHeld.Table))
            children: NumberRows = try checked(caller, rows, features, whole)
            for at in 0..<PyList_Size(rows):
                try PythonCalls::append_new(nodes, (try restored_node(caller, kinds[:], (try PythonCalls::listed(rows, at.i64())))))
            try join(caller, kinds[:], rows, nodes, &children)

handler static AskedLinks(caller: py::Object, nodes: py::Object, numbers: py::Object) for GraphLinks:
    def parts(node: i64, found: mutable darray[i64]&) -> i64:
        catch PythonGraphs::add_parts(caller, nodes, numbers, node, found):
            _: 0
            error _: -1

handler static AskedKeeper(caller: py::Object, nodes: py::Object, numbers: py::Object, kept: py::Object) for GraphKeeper:
    def keep(node: i64) -> i64:
        catch PythonGraphs::keep(caller, nodes, numbers, kept, node):
            _: 0
            error _: -1

handler static TreeLinks(nodes: py::Object, numbers: py::Object) for GraphLinks:
    def parts(node: i64, found: mutable darray[i64]&) -> i64:
        catch PythonTrees::add_children(nodes, numbers, node, found):
            _: 0
            error _: -1
