"""
A Python caller's predictions: functions that predict a state, know the goal and give a state's key, the exception of an
unknown prediction, the actions, and the number of each key met with the keys and a state of each by number.
"""
include "./followed_ways.elisa.inc"
include "./python_numbers.elisa.inc"

extern PyErr_ExceptionMatches(kind: py::Object) -> i32
extern PyErr_Clear() -> void
extern PyObject_IsTrue(value: py::Object) -> i32
extern PyDict_Clear(value: py::Object) -> void
extern PyList_SetSlice(value: py::Object, low: isize, high: isize, items: py::Object?) -> i32
extern PyList_SetItem(value: py::Object, index: isize, item: py::Object) -> i32

struct WayObjects:
    predict: py::Object
    goal: py::Object
    key: py::Object
    unknown: py::Object
    actions: py::Object
    numbers: py::Object
    keys: py::Object
    states: py::Object
    # Python's None, which stands for a state not met yet.
    nothing: py::Object

module WayLabels:
    private:
        def called(function: py::Object, state: py::Object) -> py::Object error[NumberingError]:
            get PyObject_CallOneArg(function, state) else raise NumberingError.Raised

        # What an action leads to, a new reference, or null where the prediction is unknown.
        def successor(asked: WayObjects, state: i64, act: i64) -> py::Object? error[NumberingError]:
            arguments: py::Object[2] = [try PythonNumbers::at(asked.states, state), try PythonValues::item(asked.actions, act.isize())]
            found: py::Object? = PyObject_Vectorcall(asked.predict, &arguments[0], 2, null)
            if found == null:
                raise NumberingError.Raised if PyErr_ExceptionMatches(asked.unknown) == 0
                PyErr_Clear()
            found

        def number_of(asked: WayObjects, key: py::Object) -> i64 error[NumberingError]:
            number: i64 = try PythonValues::value_number(key, asked.numbers, PyList_Size(asked.keys).i64())
            raise NumberingError.Raised if number == PyList_Size(asked.keys).i64() and PyList_Append(asked.keys, key) != 0
            number

    public:
        def of(asked: py::Object) -> WayObjects error[NumberingError]:
            WayObjects{predict: try PythonValues::item(asked, 0), goal: try PythonValues::item(asked, 1), key: try PythonValues::item(asked, 2), unknown: try PythonValues::item(asked, 3), actions: try PythonValues::item(asked, 4), numbers: try PythonValues::item(asked, 5), keys: try PythonValues::item(asked, 6), states: try PythonValues::item(asked, 7), nothing: try PythonValues::item(asked, 8)}

        def arrives(asked: WayObjects, state: py::Object) -> bool error[NumberingError]:
            said: py::Object = try called(asked.goal, state)
            defer block:
                Py_DecRef(said)
            truth: i32 = PyObject_IsTrue(said)
            raise NumberingError.Raised if truth < 0
            truth > 0

        # The number of a state, which stands for all states of its key from now on if none did.
        def entered(asked: WayObjects, state: py::Object) -> i64 error[NumberingError]:
            key: py::Object = try called(asked.key, state)
            defer block:
                Py_DecRef(key)
            number: i64 = try number_of(asked, key)
            if number >= PyList_Size(asked.states).i64():
                raise NumberingError.Raised if PyList_Append(asked.states, state) != 0
            elif Py_IsNone(try PythonNumbers::at(asked.states, number)) != 0:
                Py_IncRef(state)
                raise NumberingError.Raised if PyList_SetItem(asked.states, number.isize(), state) != 0
            number

        # The number of a key met before, or -1.
        def known(asked: WayObjects, key: py::Object) -> i64 error[NumberingError]:
            number: py::Object? = PyDict_GetItemWithError(asked.numbers, key)
            raise NumberingError.Raised if number == null and PyErr_Occurred() != null
            PyLong_AsLongLong(get number else return -1)

        def predicted(asked: WayObjects, state: i64, act: i64, leads: mutable view[i64]) -> i64 error[NumberingError] can[Abort.Panic]:
            reached: py::Object =
                found: py::Object? = try successor(asked, state, act)
                get found else return Ways::Unknown
            defer block:
                Py_DecRef(reached)
            return Ways::Arrives if try arrives(asked, reached)
            leads[0] <- try entered(asked, reached)
            Ways::Goes

        # Numbers the keys of waypoints, whose states are not known yet, and gives the numbers and the estimates.
        def waypoints(asked: WayObjects, given: py::Object) -> (numbers: darray[i64], estimates: darray[f64]) error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            items: py::Object = get PyMapping_Items(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            for place in 0..<PyList_Size(items) |numbers: darray[i64] = [], estimates: darray[f64] = []| -> (numbers, estimates):
                _ = |numbers, estimates|
                    item: py::Object = get PyList_GetItem(items, place) else raise NumberingError.Raised
                    numbers.push(try number_of(asked, (try PythonValues::item(item, 0))))
                    estimates.push(try PythonNumbers::real(try PythonValues::item(item, 1)))
                raise NumberingError.Raised if PyList_Append(asked.states, asked.nothing) != 0

        def forget(asked: WayObjects) -> void error[NumberingError]:
            PyDict_Clear(asked.numbers)
            raise NumberingError.Raised if PyList_SetSlice(asked.keys, 0, PyList_Size(asked.keys), null) != 0 or PyList_SetSlice(asked.states, 0, PyList_Size(asked.states), null) != 0
