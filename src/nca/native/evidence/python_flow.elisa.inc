"""What a Python caller knows of the types in its routes, for the walk that follows refined values through them."""
include "./python_routes.elisa.inc"

# Values that a caller spoke of, by numbers: a list of them, and a dictionary with the number of each.
struct NumberedValues:
    values: py::Object
    numbers: py::Object

module PythonFlow:
    private:
        def held(caller: py::Object, place: RouteHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def numbered(types: NumberedValues, type: py::Object) -> i64 error[NumberingError]:
            defer block:
                Py_DecRef(type)
            try PythonCalls::numbered(type, types.numbers, types.values)

        def optional_place(answer: py::Object) -> i64? error[NumberingError]:
            defer block:
                Py_DecRef(answer)
            if Py_IsNone(answer) != 0:
                null
            else:
                try PythonValues::whole(answer)

        def named_type(caller: py::Object, route: py::Object, types: NumberedValues) -> i64 error[NumberingError]:
            try numbered(types, get PyObject_CallOneArg((try held(caller, RouteHeld.OutputType)), route) else raise NumberingError.Raised)

        def element_type(caller: py::Object, type: i64, types: NumberedValues) -> i64? error[NumberingError]:
            element: py::Object = get PyObject_CallOneArg((try held(caller, RouteHeld.ElementType)), (try PythonCalls::listed(types.values, type))) else raise NumberingError.Raised
            if Py_IsNone(element) != 0:
                Py_DecRef(element)
                return null
            try numbered(types, element)

        def sequence_type(caller: py::Object, type: i64, types: NumberedValues) -> i64 error[NumberingError]:
            try numbered(types, get PyObject_CallOneArg((try held(caller, RouteHeld.SequenceType)), (try PythonCalls::listed(types.values, type))) else raise NumberingError.Raised)

        def place_given(caller: py::Object, given: py::Object, owner: py::Object, slot: i64) -> i64? error[NumberingError] can[Abort.Panic]:
            place: py::Object = try PythonCalls::integer(slot)
            defer block:
                Py_DecRef(place)
            arguments: py::Object[3] = [given, owner, place]
            try optional_place(try PythonCalls::applied((try held(caller, RouteHeld.GivenPlace)), arguments[:]))

        def place_required(caller: py::Object, requirement: py::Object, package: py::Object) -> i64? error[NumberingError]:
            try optional_place(try PythonCalls::called((try held(caller, RouteHeld.SlotPlace)), requirement, package))

        # What the caller vouches for: a number that is not negative, or None.
        def vouched(caller: py::Object, shift: py::Object, route: py::Object, made: view[i64], types: NumberedValues) -> f64? error[NumberingError] can[Abort.Panic]:
            expert: py::Object = try PythonCalls::part(route, "module")
            defer block:
                Py_DecRef(expert)
            named: py::Object = get PyTuple_New(made.len.isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(named)
            for place, type in made.enumerate():
                value: py::Object = try PythonCalls::listed(types.values, type)
                Py_IncRef(value)
                raise NumberingError.Raised if PyTuple_SetItem(named, place.isize(), value) != 0
            answer: py::Object = try PythonCalls::called(shift, expert, named)
            defer block:
                Py_DecRef(answer)
            return null if Py_IsNone(answer) != 0
            factor: f64 = PyFloat_AsDouble(answer)
            raise NumberingError.Raised if factor == -1.0 and PyErr_Occurred() != null
            if factor < 0.0 or factor - factor != 0.0:
                try PythonRefusals::refuse(try held(caller, RouteHeld.Setting))
            factor

    public:
        # Whether a function of the caller's has raised. After that nothing more is asked, and no charge is used.
        def has_raised() -> bool:
            PyErr_Occurred() != null

        handler static AskedTypes(caller: py::Object, routes: view[py::Object], shift: py::Object, types: NumberedValues) for PlanTypes:
            def type_of(node: i64) -> i64:
                return 0 if has_raised()
                catch named_type(caller, routes[node], types):
                    type: type
                    error _: 0

            def element_of(type: i64) -> i64?:
                return null if has_raised()
                catch element_type(caller, type, types):
                    element: element
                    error _: null

            def sequence_of(type: i64) -> i64:
                return 0 if has_raised()
                catch sequence_type(caller, type, types):
                    sequence: sequence
                    error _: 0

            def given_place(given: i64, owner: i64, slot: i64) -> i64?:
                return null if has_raised()
                catch place_given(caller, routes[given], routes[owner], slot):
                    place: place
                    error _: null

            def slot_place(requirement: i64, package: i64) -> i64?:
                return null if has_raised()
                catch place_required(caller, routes[requirement], routes[package]):
                    place: place
                    error _: null

            def certificate(node: i64, types_made: view[i64]) -> f64?:
                return null if has_raised()
                catch vouched(caller, shift, routes[node], types_made, types):
                    factor: factor
                    error _: null

        # The charges of the last part of some routes, by the certificates that `shift` gives.
        def charges(caller: py::Object, reading: RouteReading&, shift: py::Object, types: NumberedValues) -> FlowCharges error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            found: FlowCharges = followed(caller, reading, shift, types)
            raise NumberingError.Raised if has_raised()
            found

    private:
        def followed(caller: py::Object, reading: RouteReading&, shift: py::Object, types: NumberedValues) -> FlowCharges can[Memory.Allocate, Abort.Panic]:
            can PlanTypes with AskedTypes(caller, reading.routes[:], shift, types):
                return PlanFlow::followed_charges(reading.nodes[:])
