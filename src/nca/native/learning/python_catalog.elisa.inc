"""
The numbers of labels that a Python caller gives (THEORY §54): their places in a catalog. The caller passes tuples,
which keep the labels alive while Python code compares them, and owns the column that is written.
"""
extern PyTuple_Size(items: py::Object) -> isize
extern PyTuple_GetItem(items: py::Object, index: isize) -> py::Object?
extern PyObject_GetItem(mapping: py::Object, key: py::Object) -> py::Object?
extern PyLong_AsLongLong(value: py::Object) -> i64
extern Py_DecRef(value: py::Object) -> void

module PythonCatalog:
    public:
        # Look each label up in a mapping to numbers. False where one is missing, with Python's error, or the lengths
        # differ.
        def encoded(labels: py::Object, names: py::Object, actions: mutable view[i64]) -> bool can[Abort.Panic]:
            return false if PyTuple_Size(labels) != actions.len.isize()
            for index in 0..<actions.len |actions|:
                code: i64 =
                    label: py::Object = get PyTuple_GetItem(labels, index.isize()) else return false
                    number_of(names, label)
                return false if code < 0
                actions[index] <- code
            true

        # Number the labels that are the catalog's own objects, up to the first that is not, and tell how many those
        # are, or -1 where the lengths differ. It compares addresses alone, so no Python code runs.
        def matched(labels: view[py::Object], known: view[py::Object], actions: mutable view[i64]) -> i64 can[Abort.Panic]:
            return -1 if labels.len != actions.len
            for index, label in labels.enumerate() |first_miss: usize = labels.len, actions| -> first_miss.i64():
                if place_of(label, known) is code:
                    actions[index] <- code.i64()
                else:
                    first_miss <- index
                    break

    private:
        def place_of(label: py::Object, known: view[py::Object]) -> usize?:
            for position, key in known.enumerate():
                return position if label == key
            null

        def number_of(names: py::Object, label: py::Object) -> i64:
            number: py::Object = get PyObject_GetItem(names, label) else return -1
            defer block:
                Py_DecRef(number)
            PyLong_AsLongLong(number)
