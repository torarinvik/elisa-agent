"""
The routes of a Python caller as tables of charges, and what the caller says of the experts in them. A route is made of `Given`,
`Apply` and `Map`; the kinds of these and of the experts that are not charged themselves stand in a tuple that the caller gives.
"""
include "../credit/python_refusals.elisa.inc"
include "./step_risks.elisa.inc"

extern Py_Is(first: py::Object, second: py::Object) -> i32
extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?

# What the tuple of a caller holds for reading its routes.
const enum RouteHeld of i64:
    Given = 0
    Map = 1
    # An expert with a route of its own, one that only passes on its input under another type, and one that stands for a slot.
    Export = 2
    Upcast = 3
    Requirement = 4
    # A tuple of the kind of error and the text for a route that lies in itself.
    Cyclic = 5
    # Gives the type of a route's answer.
    OutputType = 6
    # Gives an expert's identity, or None.
    IdentityOf = 7

# What a caller wants the columns to be.
struct RouteColumns:
    # An empty list, which gets the experts in the order of their columns, and an empty dictionary for their keys.
    experts: py::Object
    keys: py::Object
    # Whether each expert object has a column of its own. Otherwise those with one identity share it, and one without an
    # identity has none.
    by_expert: bool
    # Gives the certificate of an expert that is fed through upcasts for the types its inputs had before them, or None.
    # Python's None where rates hold for such inputs as they are.
    shift: py::Object

# Whether an expert's rate holds for the inputs that it gets in a route.
enum FedInputs:
    # No upcast feeds it, or the caller takes rates to hold all the same.
    AsMeasured
    # Its rate times this factor does.
    Vouched(factor: f64)
    # Upcasts feed it, and nobody vouches for that.
    Unknown

# A route on its way into the table: first what it takes from, then itself.
struct OpenRoute:
    route: py::Object
    ready: bool
    # Whether it lies in the route of an expert, where no certificate is asked for: rates are taken to hold for what upcasts feed
    # there. It is false where the caller gives no certificates, since it makes no difference then.
    inside: bool

struct RouteReading:
    table: mutable ChargeTable
    # The route of each step, for as long as the list of the caller's that holds them.
    steps: mutable darray[py::Object]
    # The factor of each column.
    factors: mutable darray[f64]
    # Of each route by its key the step, or -1 while it is open, and what it is charged itself. A route that lies inside an
    # expert and outside too is two steps.
    places: mutable dict[i64, i64]
    sources: mutable dict[i64, i64]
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

        # Objects lie at even addresses, so the last bit is free to say where a route lies.
        def route_key(route: py::Object, inside: bool) -> i64 can[Unsafe.PointerCast]:
            address(route) + (1 if inside else 0)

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

        def is_none(value: py::Object) -> bool:
            Py_IsNone(value) != 0

        # A tuple of the values of a sequence that an attribute holds.
        def kept_parts(value: py::Object, name: cstr, kept: py::Object) -> py::Object error[NumberingError]:
            parts: py::Object = get PySequence_Tuple(try kept_part(value, name, kept)) else raise NumberingError.Raised
            try PythonCalls::append_new(kept, parts)
            parts

        def is_applied(route: py::Object, caller: py::Object) -> bool error[NumberingError]:
            not (try is_a(route, caller, RouteHeld.Given)) and not (try is_a(route, caller, RouteHeld.Map))

        # What a route gave before any upcasts of it.
        def before_upcasts(route: py::Object, caller: py::Object, kept: py::Object) -> py::Object error[NumberingError]:
            while (try is_applied(place, caller)) and (try is_a(try kept_part(place, "module", kept), caller, RouteHeld.Upcast)) |place: py::Object = route| -> place:
                place <- try PythonValues::item((try kept_parts(place, "args", kept)), 0)

        # The types that the inputs of a route's expert had before any upcasts, or null where no upcast feeds it.
        def types_before(route: py::Object, caller: py::Object, kept: py::Object) -> py::Object? error[NumberingError]:
            inputs: py::Object = try kept_parts(route, "args", kept)
            fed: bool =
                for at in 0..<PyTuple_Size(inputs) |fed: bool = false| -> fed:
                    input: py::Object = try PythonValues::item(inputs, at)
                    fed <- fed or Py_Is(try before_upcasts(input, caller, kept), input) == 0
            try types_of(inputs, caller, kept) if fed else null

        # A tuple of the types that some routes gave before any upcasts.
        def types_of(routes: py::Object, caller: py::Object, kept: py::Object) -> py::Object error[NumberingError]:
            types: py::Object = get PyTuple_New(PyTuple_Size(routes)) else raise NumberingError.Raised
            try PythonCalls::append_new(kept, types)
            for at in 0..<PyTuple_Size(routes):
                named: py::Object = get PyObject_CallOneArg((try held(caller, RouteHeld.OutputType)), (try before_upcasts((try PythonValues::item(routes, at)), caller, kept))) else raise NumberingError.Raised
                raise NumberingError.Raised if PyTuple_SetItem(types, at, named) != 0
            types

        def fed_inputs(open: OpenRoute, expert: py::Object, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> FedInputs error[NumberingError]:
            return FedInputs.AsMeasured if open.inside or is_none(columns.shift)
            types: py::Object = get (try types_before(open.route, caller, kept)) else return FedInputs.AsMeasured
            found: py::Object = try PythonCalls::called(columns.shift, expert, types)
            defer block:
                Py_DecRef(found)
            FedInputs.Unknown if is_none(found) else FedInputs.Vouched(try real(found))

        # A key that experts of one column share, or null for an expert that has none.
        def key_of(expert: py::Object, factor: f64, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> py::Object? error[NumberingError] can[Unsafe.PointerCast]:
            key: py::Object =
                if columns.by_expert:
                    place: py::Object = try PythonCalls::integer(address(expert))
                    try PythonCalls::append_new(kept, place)
                    scale: py::Object = get PyFloat_FromDouble(factor) else raise NumberingError.Raised
                    try PythonCalls::append_new(kept, scale)
                    try PythonCalls::pair(place, scale)
                else:
                    get PyObject_CallOneArg((try held(caller, RouteHeld.IdentityOf)), expert) else raise NumberingError.Raised
            try PythonCalls::append_new(kept, key)
            null if is_none(key) else key

        # What a step of this expert is charged itself, as `ChargeTable` has it, or null for the charge of the expert's own route.
        # The expert gets a column when it is met first. One with a route of its own needs that only where a factor scales it.
        def source_of(reading: mutable RouteReading&, open: OpenRoute, expert: py::Object, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> i64? error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return -1 if (try is_a(expert, caller, RouteHeld.Upcast)) or (try is_a(expert, caller, RouteHeld.Requirement))
            match try fed_inputs(open, expert, caller, columns, kept):
                FedInputs.AsMeasured:
                    return null if try is_a(expert, caller, RouteHeld.Export)
                    try column_of(reading, expert, 1.0, caller, columns, kept)
                FedInputs.Vouched(factor): try column_of(reading, expert, factor, caller, columns, kept)
                FedInputs.Unknown: -2

        def column_of(reading: mutable RouteReading&, expert: py::Object, factor: f64, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            column: i64 =
                key: py::Object = get (try key_of(expert, factor, caller, columns, kept)) else return -2
                try PythonValues::value_number(key, columns.keys, reading.factors.count.i64())
            if column == reading.factors.count.i64():
                raise NumberingError.Raised if PyList_Append(columns.experts, expert) != 0
                reading.factors.push(factor)
            -3 - column

        # Opens what a route takes from, so that it is read in the order: an expert's own route, inputs, slots.
        def with_parts(waiting: mutable darray[OpenRoute], reading: mutable RouteReading&, open: OpenRoute, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> darray[OpenRoute] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return waiting if try is_a(open.route, caller, RouteHeld.Given)
            if try is_a(open.route, caller, RouteHeld.Map):
                waiting <- waiting.push(OpenRoute{route: try kept_part(open.route, "body", kept), ready: false, inside: open.inside})
                waiting <- waiting.push(OpenRoute{route: try kept_part(open.route, "source", kept), ready: false, inside: open.inside})
                return waiting
            waiting <- try with_each(waiting, try kept_parts(open.route, "slots", kept), open.inside)
            waiting <- try with_each(waiting, try kept_parts(open.route, "args", kept), open.inside)
            expert: py::Object = try kept_part(open.route, "module", kept)
            if (try source_of(reading, open, expert, caller, columns, kept)) is source:
                reading.sources.put(route_key(open.route, open.inside), source)
            else:
                waiting <- waiting.push(OpenRoute{route: try kept_part(expert, "route", kept), ready: false, inside: not is_none(columns.shift)})
            waiting

        # Opens some routes, of which the first is read first.
        def with_each(waiting: mutable darray[OpenRoute], routes: py::Object, inside: bool) -> darray[OpenRoute] error[NumberingError] can[Memory.Allocate]:
            for back in 1..<PyTuple_Size(routes) + 1 |waiting|:
                waiting <- waiting.push(OpenRoute{route: try PythonValues::item(routes, PyTuple_Size(routes) - back), ready: false, inside: inside})
            waiting

        def place_of(reading: RouteReading&, route: py::Object, inside: bool) -> i64 can[Abort.Panic, Unsafe.PointerCast]:
            get reading.places[route_key(route, inside)] else panic("a route is read after what it takes from")

        # The steps that some routes became.
        def places_of(reading: RouteReading&, routes: py::Object, inside: bool) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(routes) |places: mutable darray[i64] = []| -> places:
                places.push(place_of(reading, try PythonValues::item(routes, at), inside))

        # Adds the step of a route, after all that it takes from.
        def with_step(table: mutable ChargeTable, reading: RouteReading&, open: OpenRoute, caller: py::Object, certified: bool, kept: py::Object) -> ChargeTable error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if try is_a(open.route, caller, RouteHeld.Given):
                StepRisks::ended(table, reading.roots[0:0], -1)
            elif try is_a(open.route, caller, RouteHeld.Map):
                source: i64[1] = [place_of(reading, try kept_part(open.route, "source", kept), open.inside)]
                StepRisks::ended(StepRisks::with_input(table, place_of(reading, try kept_part(open.route, "body", kept), open.inside), 0.0, 1.0), source[:], -1, true)
            else:
                try with_expert(table, reading, open, try kept_part(open.route, "module", kept), caller, certified, kept)

        # An expert whose slots are not as many as the calls it declares is charged something unknown.
        def with_expert(table: mutable ChargeTable, reading: RouteReading&, open: OpenRoute, expert: py::Object, caller: py::Object, certified: bool, kept: py::Object) -> ChargeTable error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            slots: darray[i64] = try places_of(reading, try kept_parts(open.route, "slots", kept), open.inside)
            inputs: darray[i64] = try places_of(reading, try kept_parts(open.route, "args", kept), open.inside)
            calls: py::Object = try kept_parts(try kept_part(expert, "manifest", kept), "calls", kept)
            if slots.count == 0 or slots.count == PyTuple_Size(calls).usize():
                StepRisks::ended(try with_slots(table, slots[:], calls), inputs[:], try own_source(reading, open, expert, caller, certified, kept))
            else:
                StepRisks::ended(table, inputs[:], -2)

        def own_source(reading: RouteReading&, open: OpenRoute, expert: py::Object, caller: py::Object, certified: bool, kept: py::Object) -> i64 error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            source: i64 = get reading.sources[route_key(open.route, open.inside)] else return place_of(reading, try kept_part(expert, "route", kept), certified)
            source

        def with_slots(table: mutable ChargeTable, slots: view[i64], calls: py::Object) -> ChargeTable error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at, slot in slots.enumerate() |table|:
                call: py::Object = try PythonValues::item(calls, at.isize())
                table <- StepRisks::with_input(table, slot, try number(call, "fixed"), try number(call, "per_element"))
            table

    public:
        # The route of an expert that has one of its own, which is the caller's to let go, or null.
        def route_of(expert: py::Object, caller: py::Object) -> py::Object? error[NumberingError]:
            return null if not try is_a(expert, caller, RouteHeld.Export)
            try PythonCalls::part(expert, "route")

        # Reads the routes in a list. A route that is met twice is one step. `kept` is a list that holds all that was met, for as
        # long as the steps are used.
        def read(caller: py::Object, routes: py::Object, columns: RouteColumns, kept: py::Object) -> RouteReading error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            reading: mutable RouteReading = RouteReading{table: StepRisks::nothing_charged(0), steps: [], factors: [], places: {}, sources: {}, roots: []}
            _ = |reading|
                for at in 0..<PyList_Size(routes).i64() |reading|:
                    route: py::Object = try PythonCalls::listed(routes, at)
                    try read_one(&reading, route, caller, &columns, kept)
                    reading.roots.push(place_of(&reading, route, false))
            reading.table.width <- PyList_Size(columns.experts).i64()
            reading

    private:
        def read_one(reading: mutable RouteReading&, route: py::Object, caller: py::Object, columns: RouteColumns&, kept: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            while waiting.count > 0 |reading, waiting: mutable darray[OpenRoute] = [OpenRoute{route: route, ready: false, inside: false}]|:
                open: OpenRoute = waiting.pop()
                known: i64 = get reading.places[route_key(open.route, open.inside)] else -2
                if open.ready:
                    reading.table <- try with_step(reading.table, reading, open, caller, not is_none(columns.shift), kept)
                    reading.places.put(route_key(open.route, open.inside), reading.steps.count.i64())
                    reading.steps.push(open.route)
                elif known == -2:
                    reading.places.put(route_key(open.route, open.inside), -1)
                    waiting <- waiting.push(OpenRoute{route: open.route, ready: true, inside: open.inside})
                    waiting <- try with_parts(waiting, reading, open, caller, columns, kept)
                elif known == -1:
                    try PythonRefusals::refuse(try held(caller, RouteHeld.Cyclic))
