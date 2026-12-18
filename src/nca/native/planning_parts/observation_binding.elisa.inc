effect Observation:
    def accept(index: usize, event: py::Object) -> bool

# Preserve the order of roots within each occupied depth. Normalize integer
# labels before indexing so a sparse horizon never requires a dense table.
handler static GroupObservations(layers: py::Object) for Observation:
    def accept(index: usize, event: py::Object) -> bool:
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
    def accept(index: usize, event: py::Object) -> bool:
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

def visit_observations(events: py::Object, count: usize) -> bool can[Observation, Abort.Panic]:
    iterator: py::Object = get PyObject_GetIter(events) else return false
    defer block:
        Py_DecRef(iterator)
    for index in 0..<count:
        event: py::Object =
            item: py::Object = get PyIter_Next(iterator) else return false
            defer block:
                Py_DecRef(item)
            get PySequence_Tuple(item) else return false
        defer block:
            Py_DecRef(event)
        return false if:
            PyTuple_Size(event) != 3
            not Observation.accept(index, event)
    if PyIter_Next(iterator) is extra:
        Py_DecRef(extra)
        return false
    PyErr_Occurred() == null

permission ObservationInput:
    includes Observation

def group_observations(events: py::Object, count: i64, layers: py::Object) -> bool can[Abort.Panic]:
    return false if count < 0 or PyDict_Size(layers) != 0
    can Observation as ObservationInput:
        can Observation with GroupObservations(layers):
            return visit_observations(events, count.usize())

def encode_observations(events: py::Object, ids: py::Object, columns: py::Object, width: i64, output: mutable view[i64]) -> bool can[Abort.Panic]:
    return false if width <= 0 or output.len % 2 != 0
    can Observation as ObservationInput:
        can Observation with StoreObservations(ids, columns, width, last_transition_row(width), output):
            return visit_observations(events, output.len / 2)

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
def discover_observations(events: py::Object, count: i64, actions: py::Object, model: py::Object, ids: py::Object, reached: py::Object, publish: fn(view[i64], view[i64], view[f64]) -> bool) -> bool error[PlanningError] can[Abort.Panic, Memory.Allocate]:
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
