extern PySet_Contains(items: py::Object, item: py::Object) -> i32
extern PySet_Size(items: py::Object) -> isize

# Choice compares every goal. Inverse inference must avoid calling
# user code for unreachable states and zero-prior goals.
effect Valuation:
    def include_state(state: py::Object) -> i32
    def include_goal(index: usize) -> bool

handler static AllValues() for Valuation:
    def include_state(state: py::Object) -> i32:
        1

    def include_goal(index: usize) -> bool:
        true

handler static SupportedValues(reached: py::Object, priors: view[f64]) for Valuation:
    def include_state(state: py::Object) -> i32:
        PySet_Contains(reached, state)

    def include_goal(index: usize) -> bool:
        priors[index] > 0.0

permission ValueInput:
    includes Valuation

def collect_values(states: view[py::Object], goals: view[py::Object], value: fn(py::Object, py::Object) -> f64, output: mutable view[f64]) -> bool can[Valuation, Abort.Panic]:
    written: usize = |output|
        return false if:
            goals.len == 0 or output.len % goals.len != 0
            states.len != output.len / goals.len
        for state in states |output, offset: mutable usize = 0| -> offset:
            enabled: bool =
                member: i32 = Valuation.include_state(state)
                return false if member < 0
                member != 0
            for column, goal in goals.enumerate() |output, offset|:
                output[offset] <-
                    if enabled and Valuation.include_goal(column):
                        score: f64 = value(goal, state)
                        return false if PyErr_Occurred() != null
                        score
                    else:
                        0.0
                offset += 1
    written == output.len

def goal_values(states: view[py::Object], goals: view[py::Object], reached: py::Object, priors: view[f64], value: fn(py::Object, py::Object) -> f64, output: mutable view[f64]) -> bool can[Abort.Panic]:
    return false if goals.len != priors.len or PySet_Size(reached) < 0
    can Valuation as ValueInput:
        can Valuation with SupportedValues(reached, priors):
            return collect_values(states, goals, value, output)

def choice_values(states: view[py::Object], goals: view[py::Object], value: fn(py::Object, py::Object) -> f64, output: mutable view[f64]) -> bool can[Abort.Panic]:
    can Valuation as ValueInput:
        can Valuation with AllValues():
            return collect_values(states, goals, value, output)

# A mapping lookup returns an owned reference. Keep it live even when
# __float__ mutates its source. collect_values checks pending exceptions.
def mapped_bound(key: py::Object, mapping: py::Object) -> f64:
    number: py::Object = get PyObject_GetItem(mapping, key) else return -1.0
    defer block:
        Py_DecRef(number)
    PyFloat_AsDouble(number)

def pack_risk_rates(rows: view[py::Object], references: view[py::Object], output: mutable view[f64]) -> bool can[Abort.Panic]:
    choice_values(rows, references, mapped_bound, output)

extern PyObject_CallOneArg(callback: py::Object, argument: py::Object) -> py::Object?
extern PyObject_Size(value: py::Object) -> isize

# Snapshot one row before converting its entries. A numeric conversion
# may run Python code that mutates the sequence returned by the callback.
def feature_row(features: py::Object, state: py::Object, width: usize, tuple_type: py::Object, list_type: py::Object) -> py::Object?:
    row: py::Object = get PyObject_CallOneArg(features, state) else return null
    if PyObject_Size(row) != width.isize():
        Py_DecRef(row)
        return null
    take_row(row, width.isize(), tuple_type, list_type)

def inverse_features(states: py::Object, reached: py::Object, features: py::Object, width: i64, output: mutable view[f64]) -> bool can[Abort.Panic]:
    tuple_type: py::Object = get tuple_row_type() else return false
    defer block:
        Py_DecRef(tuple_type)
    list_type: py::Object = get list_row_type() else return false
    defer block:
        Py_DecRef(list_type)
    iterator: py::Object = get PyObject_GetIter(states) else return false
    defer block:
        Py_DecRef(iterator)
    written: usize = |output|
        count: isize = PyObject_Size(states)
        return false if count < 0 or width < 0 or PySet_Size(reached) < 0
        if count > 0:
            return false if output.len % count.usize() != 0 or output.len / count.usize() != width.usize()
        for index in 0..<count |output, start: mutable usize = 0| -> start:
            state: py::Object = get PyIter_Next(iterator) else return false
            defer block:
                Py_DecRef(state)
            offset: usize = start
            start += width.usize()
            member: i32 = PySet_Contains(reached, state)
            return false if member < 0
            if member == 0:
                for column in 0..<width.usize() |output|:
                    output[offset + column] <- 0.0
            else:
                row: py::Object = get feature_row(features, state, width.usize(), tuple_type, list_type) else return false
                defer block:
                    Py_DecRef(row)
                return false if PyTuple_Size(row) != width.isize()
                for column in 0..<width.usize() |output|:
                    output[offset + column] <-
                        score: f64 =
                            item: py::Object = get PyTuple_GetItem(row, column.isize()) else return false
                            PyFloat_AsDouble(item)
                        return false if score == -1.0 and PyErr_Occurred() != null
                        score
    if PyIter_Next(iterator) is extra:
        Py_DecRef(extra)
        return false
    written == output.len and PyErr_Occurred() == null
