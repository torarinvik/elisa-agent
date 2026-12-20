# Host conversion only. Hold each row through both label lookups, even if
# hashing a label runs arbitrary Python code.
extern PyIter_Check(items: py::Object) -> i32
extern PyIter_Next(items: py::Object) -> py::Object?
extern PyObject_Type(item: py::Object) -> py::Object?
extern PyObject_CallOneArg(function: py::Object, item: py::Object) -> py::Object?
extern PyTuple_Size(items: py::Object) -> isize
extern PyTuple_GetItem(items: py::Object, index: isize) -> py::Object?
extern PyDict_GetItemWithError(items: py::Object, key: py::Object) -> py::Object?
extern PyLong_AsLongLong(item: py::Object) -> i64
extern Py_DecRef(item: py::Object) -> void

def label_code(labels: py::Object, label: py::Object) -> i64:
    code: py::Object = get PyDict_GetItemWithError(labels, label) else return -1
    PyLong_AsLongLong(code)

# Transfer an exact tuple directly. Other iterables use Python pair unpacking,
# which consumes at most three items even for a malformed unbounded row.
def take_pair(item: py::Object, tuple_type: py::Object, unpack: py::Object) -> py::Object?:
    if PyObject_Type(item) is kind:
        defer block:
            Py_DecRef(kind)
        return item if kind == tuple_type
        defer block:
            Py_DecRef(item)
        return PyObject_CallOneArg(unpack, item)
    Py_DecRef(item)
    null
