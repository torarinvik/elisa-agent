"""Places of a Python caller, which says of each in which others it lies."""
include "./learning.elisa.inc"
include "./calls.elisa.inc"

extern PySequence_List(value: py::Object) -> py::Object?
extern PyDict_Update(value: py::Object, other: py::Object) -> i32

# The places that a learner is to know next.
struct PlacesMet:
    # The numbers of the places that it knows, a dictionary, and those of the new ones.
    known: py::Object
    fresh: py::Object
    # The new places in the order of their numbers, a list.
    named: py::Object

module PythonPlaces:
    private:
        # The number of a place, which gets the next one if it has none.
        def number_of(met: PlacesMet, place: py::Object) -> i64 error[NumberingError]:
            _ =
                known: i64 = try PythonValues::number_held(met.known, place)
                return known if known != PythonValues::Unnumbered
            next: i64 = (PyDict_Size(met.known) + PyList_Size(met.named)).i64()
            _ =
                number: i64 = try PythonValues::value_number(place, met.fresh, next)
                return number if number < next
            raise NumberingError.Raised if PyList_Append(met.named, place) != 0
            next

        # Numbers the places that a new place lies in, the nearest first.
        def wider_of(met: PlacesMet, wider: py::Object, place: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            around: py::Object =
                said: py::Object = get PyObject_CallOneArg(wider, place) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(said)
                get PySequence_List(said) else raise NumberingError.Raised
            defer block:
                Py_DecRef(around)
            for at in 0..<PyList_Size(around).i64() |numbers: darray[i64] = []| -> numbers:
                numbers.push(try number_of(met, try PythonCalls::listed(around, at)))

        # Names a place, and after it those that it lies in and those that they lie in, each once.
        def named(learner: mutable CreditLearner&, met: PlacesMet, wider: py::Object, place: py::Object) -> i64 error[NumberingError, CreditError] can[Memory.Allocate, Abort.Panic]:
            number: i64 = try number_of(met, place)
            _ = |learner|
                rows, ends =
                    while ends.count.i64() < PyList_Size(met.named).i64() |rows: darray[i64] = [], ends: darray[i64] = []| -> (rows, ends):
                        rows.extend((try wider_of(met, wider, try PythonCalls::listed(met.named, ends.count.i64())))[:])
                        ends.push(rows.count.i64())
                try CreditLearning::add_places(learner, rows[:], ends[:])
            raise NumberingError.Raised if PyDict_Update(met.known, met.fresh) != 0
            number

    public:
        # The number of a place, which it gets when it is first met, as do the places that it lies in. `wider` is asked for these,
        # once for each place, and nothing is named if it raises.
        def number(learner: mutable CreditLearner&, known: py::Object, wider: py::Object, place: py::Object) -> i64 error[NumberingError, CreditError] can[Memory.Allocate, Abort.Panic]:
            _ =
                number: i64 = try PythonValues::number_held(known, place)
                return number if number != PythonValues::Unnumbered
            fresh: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(fresh)
            places: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(places)
            try named(learner, PlacesMet{known: known, fresh: fresh, named: places}, wider, place)
