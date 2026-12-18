effect Observation:
    def accept(index: usize, state: py::Object, action: py::Object?, horizon: py::Object) -> bool

# Preserve the order of roots within each occupied depth. Normalize integer
# labels before indexing so a sparse horizon never requires a dense table.
handler static GroupObservations(layers: py::Object) for Observation:
    def accept(index: usize, state: py::Object, action: py::Object?, horizon: py::Object) -> bool:
        depth: py::Object = get PyNumber_Index(horizon) else return false
        defer block:
            Py_DecRef(depth)
        return false if PyLong_AsLongLong(depth) < 1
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
    def accept(index: usize, state: py::Object, action: py::Object?, horizon: py::Object) -> bool:
        output[2 * index] <-
            row = label_number(ids, state)
            return false if row < 0 or row > last_row
            column: i64 =
                selected: py::Object = get action else return false
                label_number(columns, selected)
            return false if column < 0 or column >= width
            row * width + column
        output[2 * index + 1] <-
            left = PyLong_AsLongLong(horizon)
            return false if left == -1 and PyErr_Occurred() != null
            left
        true

handler static StoreQueries(ids: py::Object, output: mutable view[i64]) for Observation:
    def accept(index: usize, state: py::Object, action: py::Object?, horizon: py::Object) -> bool:
        output[2 * index] <-
            number = known_target(ids, state)
            return false if number < 0
            number
        output[2 * index + 1] <-
            left = PyLong_AsLongLong(horizon)
            return false if left < 1
            left
        true

extern PyTuple_New(size: isize) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?

def tuple_row_type() -> py::Object?:
    empty: py::Object = get PyTuple_New(0) else return null
    defer block:
        Py_DecRef(empty)
    PyObject_Type(empty)

def list_row_type() -> py::Object?:
    empty: py::Object = get PyList_New(0) else return null
    defer block:
        Py_DecRef(empty)
    PyObject_Type(empty)

# Transfer the caller's owned reference for exact tuples. Other rows must
# stay alive until their fields have been copied.
def take_row(item: py::Object, width: isize, tuple_type: py::Object, list_type: py::Object) -> py::Object?:
    if PyObject_Type(item) is kind:
        defer block:
            Py_DecRef(kind)
        return item if kind == tuple_type
        defer block:
            Py_DecRef(item)
        return snapshot_row(item, width, kind == list_type)
    Py_DecRef(item)
    null

# A custom iterator may disagree with its length or never finish. Ignore
# its length hint and consume only through the first excess field.
def snapshot_row(item: py::Object, width: isize, plain_list: bool) -> py::Object?:
    if plain_list:
        return null if PyList_Size(item) != width
        return PySequence_Tuple(item)
    row: py::Object = get PyObject_GetIter(item) else return null
    defer block:
        Py_DecRef(row)
    fields: py::Object = get PyList_New(0) else return null
    defer block:
        Py_DecRef(fields)
    for index in 0..<width:
        field: py::Object = get PyIter_Next(row) else return null
        defer block:
            Py_DecRef(field)
        return null if PyList_Append(fields, field) != 0
    return null if not row_ended(row)
    PySequence_Tuple(fields)

def visit_tuple(index: usize, row: py::Object, width: isize) -> bool can[Observation, Abort.Panic]:
    return false if PyTuple_Size(row) != width
    state: py::Object = get PyTuple_GetItem(row, 0) else return false
    second: py::Object = get PyTuple_GetItem(row, 1) else return false
    return Observation.accept(index, state, null, second) if width == 2
    horizon: py::Object = get PyTuple_GetItem(row, 2) else return false
    Observation.accept(index, state, second, horizon)

def row_ended(row: py::Object) -> bool:
    if PyIter_Next(row) is extra:
        Py_DecRef(extra)
        return false
    PyErr_Occurred() == null

# A producer may be unbounded. Retain each field only until the handler returns.
def visit_stream(index: usize, item: py::Object, width: isize) -> bool can[Observation, Abort.Panic]:
    row: py::Object = get PyObject_GetIter(item) else return false
    defer block:
        Py_DecRef(row)
    state: py::Object = get PyIter_Next(row) else return false
    defer block:
        Py_DecRef(state)
    second: py::Object = get PyIter_Next(row) else return false
    defer block:
        Py_DecRef(second)
    if width == 2:
        return false if not row_ended(row)
        return Observation.accept(index, state, null, second)
    horizon: py::Object = get PyIter_Next(row) else return false
    defer block:
        Py_DecRef(horizon)
    return false if not row_ended(row)
    Observation.accept(index, state, second, horizon)

def visit_observations(events: view[py::Object], width: isize) -> bool can[Observation, Abort.Panic]:
    tuple_type: py::Object = get tuple_row_type() else return false
    defer block:
        Py_DecRef(tuple_type)
    list_type: py::Object = get list_row_type() else return false
    defer block:
        Py_DecRef(list_type)
    # Exact tuples are pinned by the outer view. Freeze lists before callbacks
    # and respect overridden iteration on subclasses.
    for index, item in events.enumerate():
        kind: py::Object = get PyObject_Type(item) else return false
        defer block:
            Py_DecRef(kind)
        if kind == tuple_type:
            return false if not visit_tuple(index, item, width)
        elif kind == list_type:
            return false if PyList_Size(item) != width
            snapshot: py::Object = get PySequence_Tuple(item) else return false
            defer block:
                Py_DecRef(snapshot)
            return false if not visit_tuple(index, snapshot, width)
        else:
            return false if not visit_stream(index, item, width)
    PyErr_Occurred() == null

permission ObservationInput:
    includes Observation

def group_observations(events: view[py::Object], count: i64, layers: py::Object) -> bool can[Abort.Panic]:
    return false if count < 0 or count.usize() != events.len or PyDict_Size(layers) != 0
    can Observation as ObservationInput:
        can Observation with GroupObservations(layers):
            return visit_observations(events, 3)

def encode_queries(queries: view[py::Object], ids: py::Object, output: mutable view[i64]) -> bool can[Abort.Panic]:
    return false if output.len % 2 != 0 or queries.len != output.len / 2
    can Observation as ObservationInput:
        can Observation with StoreQueries(ids, output):
            return visit_observations(queries, 2)

def encode_observations(events: view[py::Object], ids: py::Object, columns: py::Object, width: i64, output: mutable view[i64]) -> bool can[Abort.Panic]:
    return false if width <= 0 or output.len % 2 != 0 or events.len != output.len / 2
    can Observation as ObservationInput:
        can Observation with StoreObservations(ids, columns, width, last_transition_row(width), output):
            return visit_observations(events, 3)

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
