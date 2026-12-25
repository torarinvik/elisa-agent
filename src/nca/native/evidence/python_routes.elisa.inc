"""
The routes of a Python caller as plans whose charges can be told, and what the caller says of the types in them. The kinds of
which a route is made stand in a tuple that the caller gives.
"""
include "../credit/python_refusals.elisa.inc"
include "./plan_flow.elisa.inc"

extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?

# What the tuple of a caller holds for reading its routes.
const enum RouteHeld of i64:
    # The kinds of routes: what is given, an expert applied, and a route run on every element.
    Given = 0
    Apply = 1
    Map = 2
    # Kinds of experts: one with a route of its own, one that only passes on its input under another type, and one that stands
    # for a slot.
    Export = 3
    Upcast = 4
    Requirement = 5
    # A tuple of the kind of error and the text for a route that lies in itself.
    Cyclic = 6
    # Gives an expert's identity, or None.
    IdentityOf = 7
    # Give the type of a route's answer, the type of the elements of a type or None, and the type of its sequences.
    OutputType = 8
    ElementType = 9
    SequenceType = 10
    # Give which input of a package or of one of its slots a given value is, and which slot of a package a requirement stands
    # for, or None.
    GivenPlace = 11
    SlotPlace = 12
    # The kind of error and the text for a rate, a length or a level that is none.
    Setting = 13

# What a caller wants the columns of its experts to be.
struct RouteColumns:
    # An empty list, which gets the experts in the order of their columns, and an empty dictionary for their keys.
    experts: py::Object
    keys: py::Object
    # Whether each expert object has a column of its own. Otherwise those with one identity share it, and one without an
    # identity has none.
    by_expert: bool

# A route on its way into the plan: first what it takes from, then itself.
struct OpenRoute:
    route: py::Object
    ready: bool

struct RouteReading:
    nodes: mutable darray[PlanPart]
    # The route of each part, for as long as the list of the caller's that holds them.
    routes: mutable darray[py::Object]
    # Of each route by its address the part, or -1 while it is open, and the number of its expert.
    places: mutable dict[i64, i64]
    experts: mutable dict[i64, i64]
    roots: mutable darray[i64]

module PythonRoutes:
    private:
        def held(caller: py::Object, place: RouteHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def is_a(value: py::Object, caller: py::Object, kind: RouteHeld) -> bool error[NumberingError]:
            told: i32 = PyObject_IsInstance(value, try held(caller, kind))
            raise NumberingError.Raised if told < 0
            told != 0

        def address(value: py::Object) -> i64 can[Unsafe.PointerCast]:
            value.cast[uintptr].i64()

        # An attribute that lives as long as `kept`, a list of the caller's.
        def kept_part(value: py::Object, name: cstr, kept: py::Object) -> py::Object error[NumberingError]:
            found: py::Object = try PythonCalls::part(value, name)
            try PythonCalls::append_new(kept, found)
            found

        def number(value: py::Object, name: cstr) -> f64 error[NumberingError]:
            found: py::Object = try PythonCalls::part(value, name)
            defer block:
                Py_DecRef(found)
            try real(found)

        def real(value: py::Object) -> f64 error[NumberingError]:
            found: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if found == -1.0 and PyErr_Occurred() != null
            found

        # A tuple of the values of a sequence that an attribute holds.
        def kept_parts(value: py::Object, name: cstr, kept: py::Object) -> py::Object error[NumberingError]:
            parts: py::Object = get PySequence_Tuple(try kept_part(value, name, kept)) else raise NumberingError.Raised
            try PythonCalls::append_new(kept, parts)
            parts

        def form_of(route: py::Object, caller: py::Object, kept: py::Object) -> PartForm error[NumberingError]:
            return PartForm.Given if try is_a(route, caller, RouteHeld.Given)
            return PartForm.Map if try is_a(route, caller, RouteHeld.Map)
            return PartForm.Unknown if not try is_a(route, caller, RouteHeld.Apply)
            expert: py::Object = try kept_part(route, "module", kept)
            if try is_a(expert, caller, RouteHeld.Export):
                PartForm.Package
            elif try is_a(expert, caller, RouteHeld.Upcast):
                PartForm.Refinement
            elif try is_a(expert, caller, RouteHeld.Requirement):
                PartForm.Requirement
            else:
                PartForm.Expert

        # The number of an expert, which gets a column when it is met first, or -1 for one that has none.
        def number_of(expert: py::Object, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> i64 error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            number: i64 =
                key: py::Object = try PythonCalls::integer(address(expert)) if columns.by_expert else (get PyObject_CallOneArg((try held(caller, RouteHeld.IdentityOf)), expert) else raise NumberingError.Raised)
                try PythonCalls::append_new(kept, key)
                return -1 if Py_IsNone(key) != 0
                try PythonValues::value_number(key, columns.keys, PyList_Size(columns.experts).i64())
            raise NumberingError.Raised if number == PyList_Size(columns.experts).i64() and PyList_Append(columns.experts, expert) != 0
            number

        # Opens what a route takes from, so that it is read in the order: an expert's own route, inputs, slots.
        def with_parts(waiting: mutable darray[OpenRoute], reading: mutable RouteReading&, route: py::Object, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> darray[OpenRoute] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            match try form_of(route, caller, kept):
                PartForm.Given: waiting
                PartForm.Unknown: waiting
                PartForm.Map:
                    waiting <- waiting.push(OpenRoute{route: try kept_part(route, "body", kept), ready: false})
                    waiting <- waiting.push(OpenRoute{route: try kept_part(route, "source", kept), ready: false})
                    waiting
                PartForm.Expert:
                    reading.experts.put(address(route), try number_of((try kept_part(route, "module", kept)), caller, columns, kept))
                    try with_applied(waiting, route, kept)
                PartForm.Package:
                    waiting <- try with_applied(waiting, route, kept)
                    waiting <- waiting.push(OpenRoute{route: try kept_part(try kept_part(route, "module", kept), "route", kept), ready: false})
                    waiting
                PartForm.Refinement: try with_applied(waiting, route, kept)
                PartForm.Requirement: try with_applied(waiting, route, kept)

        def with_applied(waiting: mutable darray[OpenRoute], route: py::Object, kept: py::Object) -> darray[OpenRoute] error[NumberingError] can[Memory.Allocate]:
            waiting <- try with_each(waiting, try kept_parts(route, "slots", kept))
            try with_each(waiting, try kept_parts(route, "args", kept))

        # Opens some routes, of which the first is read first.
        def with_each(waiting: mutable darray[OpenRoute], routes: py::Object) -> darray[OpenRoute] error[NumberingError] can[Memory.Allocate]:
            for back in 1..<PyTuple_Size(routes) + 1 |waiting|:
                waiting <- waiting.push(OpenRoute{route: try PythonValues::item(routes, PyTuple_Size(routes) - back), ready: false})
            waiting

        def place_of(reading: RouteReading&, route: py::Object) -> i64 can[Abort.Panic, Unsafe.PointerCast]:
            get reading.places[address(route)] else panic("a route is read after what it takes from")

        # The parts that some routes became.
        def places_of(reading: RouteReading&, routes: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(routes) |places: mutable darray[i64] = []| -> places:
                places.push(place_of(reading, try PythonValues::item(routes, at)))

        # A route as a part of the plan, after all that it takes from.
        def node_of(reading: RouteReading&, route: py::Object, caller: py::Object, kept: py::Object) -> PlanPart error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            form: PartForm = try form_of(route, caller, kept)
            if form == PartForm.Given or form == PartForm.Unknown:
                PlanPart{form: form, expert: -1, inputs: [], slots: [], route: -1, counted: true}
            elif form == PartForm.Map:
                PlanPart{form: form, expert: -1, inputs: [place_of(reading, try kept_part(route, "source", kept))], slots: [], route: place_of(reading, try kept_part(route, "body", kept)), counted: true}
            else:
                try applied_node(reading, route, form, try kept_part(route, "module", kept), kept)

        def applied_node(reading: RouteReading&, route: py::Object, form: PartForm, expert: py::Object, kept: py::Object) -> PlanPart error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            fillings: darray[i64] = try places_of(reading, try kept_parts(route, "slots", kept))
            calls: py::Object = try kept_parts(try kept_part(expert, "manifest", kept), "calls", kept)
            counted: bool = fillings.count == 0 or fillings.count == PyTuple_Size(calls).usize()
            PlanPart{
                form: form,
                expert: get reading.experts[address(route)] else -1,
                inputs: try places_of(reading, try kept_parts(route, "args", kept)),
                slots: [try filling_of(filling, slot.isize(), calls, counted) for slot, filling in fillings.enumerate()],
                route: place_of(reading, try kept_part(expert, "route", kept)) if form == PartForm.Package else -1,
                counted: counted}

        def filling_of(filling: i64, slot: isize, calls: py::Object, counted: bool) -> SlotFilling error[NumberingError]:
            return SlotFilling{node: filling, fixed: 0.0, per_element: 0.0} if not counted
            call: py::Object = try PythonValues::item(calls, slot)
            SlotFilling{node: filling, fixed: try number(call, "fixed"), per_element: try number(call, "per_element")}

        def read_one(reading: mutable RouteReading&, route: py::Object, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            while waiting.count > 0 |reading, waiting: mutable darray[OpenRoute] = [OpenRoute{route: route, ready: false}]|:
                open: OpenRoute = waiting.pop()
                known: i64 = get reading.places[address(open.route)] else -2
                if open.ready:
                    node: PlanPart = try node_of(reading, open.route, caller, kept)
                    reading.places.put(address(open.route), reading.nodes.count.i64())
                    reading.nodes.push(node)
                    reading.routes.push(open.route)
                elif known == -2:
                    reading.places.put(address(open.route), -1)
                    waiting <- waiting.push(OpenRoute{route: open.route, ready: true})
                    waiting <- try with_parts(waiting, reading, open.route, caller, columns, kept)
                elif known == -1:
                    try PythonRefusals::refuse(try held(caller, RouteHeld.Cyclic))

    public:
        # Gives the experts of a list the first columns.
        def with_columns(caller: py::Object, first: py::Object, columns: RouteColumns, kept: py::Object) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyList_Size(first).i64():
                _ = try number_of((try PythonCalls::listed(first, at)), caller, &columns, kept)

        # Reads the routes in a list. A route that is met twice is one part. `kept` is a list that holds all that was met, for as
        # long as the parts are used.
        def read(caller: py::Object, routes: py::Object, columns: RouteColumns, kept: py::Object) -> RouteReading error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyList_Size(routes).i64() |reading: mutable RouteReading = RouteReading{nodes: [], routes: [], places: {}, experts: {}, roots: []}| -> reading:
                route: py::Object = try PythonCalls::listed(routes, at)
                try read_one(&reading, route, caller, &columns, kept)
                reading.roots.push(place_of(&reading, route))
