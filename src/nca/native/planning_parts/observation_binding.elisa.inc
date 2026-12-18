effect Observation:
    def accept(index: usize, event: py::Object) -> bool

# Preserve the order of roots within each occupied depth. Normalize integer
# labels before indexing so a sparse horizon never requires a dense table.
handler static GroupObservations(layers: py::Object) for Observation:
    def accept(index: usize, item: py::Object) -> bool:
        event: py::Object = get observation_triple(item) else return false
        defer block:
            Py_DecRef(event)
        depth: py::Object =
            horizon: py::Object = get PyTuple_GetItem(event, 2) else return false
            get PyNumber_Index(horizon) else return false
        defer block:
            Py_DecRef(depth)
        return false if PyLong_AsLongLong(depth) < 1
        state: py::Object = get PyTuple_GetItem(event, 0) else return false
        layer: py::Object =
            if PyDict_GetItemWithError(layers, depth) is existing:
                Py_IncRef(existing)
                existing
            else:
                return false if PyErr_Occurred() != null
                first: py::Object = get PyList_New(0) else return false
                if PyDict_SetItem(layers, depth, first) != 0:
                    Py_DecRef(first)
                    return false
                first
        defer block:
            Py_DecRef(layer)
        PyList_Append(layer, state) == 0

# A state must have room for every action in its row. Compute the bound
# once per batch, even when the caller supplies a malformed state ID.
def last_transition_row(width: i64) -> i64:
    (9223372036854775807 - (width - 1)) / width

handler static StoreObservations(ids: py::Object, columns: py::Object, width: i64, last_row: i64, output: mutable view[i64]) for Observation:
    def accept(index: usize, item: py::Object) -> bool:
        event: py::Object = get observation_triple(item) else return false
        defer block:
            Py_DecRef(event)
        output[2 * index] <-
            row: i64 =
                state: py::Object = get PyTuple_GetItem(event, 0) else return false
                label_number(ids, state)
            return false if row < 0 or row > last_row
            column: i64 =
                action: py::Object = get PyTuple_GetItem(event, 1) else return false
                label_number(columns, action)
            return false if column < 0 or column >= width
            row * width + column
        output[2 * index + 1] <-
            left: i64 =
                horizon: py::Object = get PyTuple_GetItem(event, 2) else return false
                PyLong_AsLongLong(horizon)
            return false if left == -1 and PyErr_Occurred() != null
            left
        true

# Freeze a triple before hashing its labels, which may mutate the source.
def observation_triple(item: py::Object) -> py::Object?:
    _ =
        event: py::Object = get PySequence_Tuple(item) else return null
        return event if PyTuple_Size(event) == 3
        Py_DecRef(event)
    null

extern PyTuple_New(size: isize) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?

def store_query(ids: py::Object, state: py::Object, horizon: py::Object, output: mutable view[i64], index: usize) -> bool can[Abort.Panic]:
    output[2 * index] <-
        number = known_target(ids, state)
        return false if number < 0
        number
    output[2 * index + 1] <-
        left = PyLong_AsLongLong(horizon)
        return false if left < 1
        left
    true

def store_query_pair(ids: py::Object, pair: py::Object, output: mutable view[i64], index: usize) -> bool can[Abort.Panic]:
    return false if PyTuple_Size(pair) != 2
    state: py::Object = get PyTuple_GetItem(pair, 0) else return false
    horizon: py::Object = get PyTuple_GetItem(pair, 1) else return false
    store_query(ids, state, horizon, output, index)

handler static StoreQueries(list_type: py::Object, tuple_type: py::Object, ids: py::Object, output: mutable view[i64]) for Observation:
    def accept(index: usize, item: py::Object) -> bool:
        # The outer view pins exact tuples and both borrowed fields. Subclasses
        # can override iteration, so they must use ordinary pair unpacking.
        _ =
            kind: py::Object = get PyObject_Type(item) else return false
            defer block:
                Py_DecRef(kind)
            return store_query_pair(ids, item, output, index) if kind == tuple_type
            if kind == list_type:
                return false if PyList_Size(item) != 2
                pair: py::Object = get PySequence_Tuple(item) else return false
                defer block:
                    Py_DecRef(pair)
                return store_query_pair(ids, pair, output, index)
        # Unpack only through the first excess item, even for an infinite row.
        row: py::Object = get PyObject_GetIter(item) else return false
        defer block:
            Py_DecRef(row)
        state: py::Object = get PyIter_Next(row) else return false
        defer block:
            Py_DecRef(state)
        horizon: py::Object = get PyIter_Next(row) else return false
        defer block:
            Py_DecRef(horizon)
        if PyIter_Next(row) is extra:
            Py_DecRef(extra)
            return false
        return false if PyErr_Occurred() != null
        store_query(ids, state, horizon, output, index)

def visit_observations(events: view[py::Object]) -> bool can[Observation, Abort.Panic]:
    for index, item in events.enumerate():
        return false if not Observation.accept(index, item)
    PyErr_Occurred() == null

permission ObservationInput:
    includes Observation

def group_observations(events: view[py::Object], count: i64, layers: py::Object) -> bool can[Abort.Panic]:
    return false if count < 0 or count.usize() != events.len or PyDict_Size(layers) != 0
    can Observation as ObservationInput:
        can Observation with GroupObservations(layers):
            return visit_observations(events)

def encode_queries(queries: view[py::Object], ids: py::Object, output: mutable view[i64]) -> bool can[Abort.Panic]:
    return false if output.len % 2 != 0 or queries.len != output.len / 2
    tuple_type: py::Object =
        empty: py::Object = get PyTuple_New(0) else return false
        defer block:
            Py_DecRef(empty)
        get PyObject_Type(empty) else return false
    defer block:
        Py_DecRef(tuple_type)
    list_type: py::Object =
        empty: py::Object = get PyList_New(0) else return false
        defer block:
            Py_DecRef(empty)
        get PyObject_Type(empty) else return false
    defer block:
        Py_DecRef(list_type)
    can Observation as ObservationInput:
        can Observation with StoreQueries(list_type, tuple_type, ids, output):
            return visit_observations(queries)

def encode_observations(events: view[py::Object], ids: py::Object, columns: py::Object, width: i64, output: mutable view[i64]) -> bool can[Abort.Panic]:
    return false if width <= 0 or output.len % 2 != 0 or events.len != output.len / 2
    can Observation as ObservationInput:
        can Observation with StoreObservations(ids, columns, width, last_transition_row(width), output):
            return visit_observations(events)

extern PyDict_New() -> py::Object?
extern PyDict_Keys(mapping: py::Object) -> py::Object?
extern PyList_GetItem(items: py::Object, index: isize) -> py::Object?

handler static SparseRoots(layers: py::Object) for TransitionRoots:
    def group(position: isize, depth: i64) -> py::Object?:
        key: py::Object = get PyLong_FromLongLong(depth) else return null
        defer block:
            Py_DecRef(key)
        PyDict_GetItemWithError(layers, key)

def earlier_horizon(left: i64, right: i64) -> bool:
    left < right

# Hold roots in private lists so callbacks can mutate the original input.
# Only occupied depths are sorted. Discovery visits them in reverse order.
def discover_observations(events: view[py::Object], count: i64, actions: py::Object, model: py::Object, ids: py::Object, reached: py::Object, publish: fn(view[i64], view[i64], view[f64]) -> bool) -> bool error[PlanningError] can[Abort.Panic, Memory.Allocate]:
    layers: py::Object = get PyDict_New() else return false
    defer block:
        Py_DecRef(layers)
    return false if not group_observations(events, count, layers)
    depths: mutable darray[i64] =
        keys: py::Object = get PyDict_Keys(layers) else return false
        defer block:
            Py_DecRef(keys)
        for index in 0..<PyList_Size(keys) |ordered: mutable darray[i64] = []| -> ordered:
            key: py::Object = get PyList_GetItem(keys, index) else return false
            ordered <- ordered.push(PyLong_AsLongLong(key))
    sort[i64](depths, earlier_horizon)
    raise PlanningError.InvalidGraph if PyDict_Size(ids) != 0
    can TransitionRoots as RootInput:
        can TransitionRoots with SparseRoots(layers):
            return true if discover_rows(depths[:], depths.count.isize(), actions, model, ids, reached, publish)
            return false if PyErr_Occurred() != null
            raise PlanningError.InvalidGraph
